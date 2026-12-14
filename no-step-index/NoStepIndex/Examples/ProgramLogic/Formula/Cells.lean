import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.Examples.ProgramLogic.Formula.Client
import NoStepIndex.Examples.ProgramLogic.Foundations.Callback
import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial
import NoStepIndex.HeapLang.Adequacy

/-! # Two callbacks through cells, in one world

The callback that stores itself (`exchange`,
`NoStepIndex/Examples/ProgramLogic/Foundations/Callback.lean`) and Landin's knot computing the
factorial (`factV`, `NoStepIndex/Examples/ProgramLogic/Knowledge/KnotFactorial.lean`) at the
HeapLang world of the formula language (`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`).
Both use the same code of a cell (`makeCell`), at two types of arguments, and both export weakest
preconditions at what is known. The callback is proved once, for every signature with the
connectives (`NoStepIndex/Examples/ProgramLogic/Formula/Client.lean`); here it is the client at the
level of the world and its full mask. The factorial is proved here, on codes, as in its file.

**The contracts.** The claim of a task `unitCall f` is about the call `f #()` at the full mask,
with the postcondition `True`; the claim of the factorial `factCall f n` is about the call
`f #n`, with the postcondition `v = #(factorial n)`. Both are claims of families of codes
(`Encoded.claim`): their postconditions are codes of facts (`Encoded.fact`), whose meanings are
the facts. The cell of tasks `taskCell l` holds a value with the persistent claim of a task about
it; the cell of the factorial `factCell l` holds a value with its claims at every argument. The
invariant of a cell is the handle of its code in the namespace of all the local names
(`Encoded.handle`); the meaning of the cell is stated (`makeCell`), so the proof mode sees it
where the cell is opened. The claim of a task and the cell of tasks are, by computation, those of
the client at the level of the world (`FormulaClient.unitCall`, `FormulaClient.taskCell`).

**The proofs.** The theorems of the callback are those of the client at the level of the world,
one line each: `exchange l` is a known task from the handle of its cell, by coinduction for one
claim (`exchange_known`, `FormulaClient.exchange_known`), and the program that allocates a cell,
exchanges once and runs the occupant is safe from the empty heap (`exchange_safe`,
`FormulaClient.exchange_safe`). The factorial is a known claim at every argument from the handle
of its cell (`factorial_known`): the recursive call is a claim of the global knowledge, run
through the licence, whose postcondition is read back by its code and seen as its meaning
(`Encoded.fact_pred`). The cell of the factorial is allocated from a body that uses its own handle
(`install_fact`, by `Encoded.inv_alloc_self`); the caller of the cell never sees the code in it
(`call_fact`).

| Statement | Here |
|---|---|
| the claims of a task and of the factorial | `unitCall`, `factCall` |
| their cells | `taskCell`, `factCell` |
| `exchange l` is a known task, from the handle | `exchange_known` |
| the factorial through the cell is known at every argument | `factorial_known` |
| the same, as weakest preconditions at what is known | `exchange_run`, `factorial_run` |
| allocate the cell of the factorial, from a body that uses the handle | `install_fact` |
| `λ _, #()` is a known task | `skip_known` |
| call the content of the cell | `call_fact`, `run_cell` |
| the knot computes `120` from the empty heap | `factorial_main`, `factorial_result` |
| allocate a cell, exchange once, run the occupant: safe | `demo_closed`, `exchange_safe` | -/

noncomputable section

namespace NoStepIndex
namespace FormulaWorld
namespace Cells
open Formula
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Foundations.Callback (exchange skipV)
open KnotFactorial (factorial factorial_succ factV)

/-- The claim of a task: the call `f #()` at the full mask, with the postcondition `True`. -/
abbrev unitCall (f : Val) (_ : Unit) : C :=
  Encoded.claim (L := level) full hl(v(&f) #()) (fun _ => Encoded.fact True)

/-- The cell of tasks: `l` holds a value with the persistent claim of a task about it. -/
abbrev taskCell (l : Loc) : Encoded level := makeCell l Unit unitCall

/-- The claim of the factorial: the call `f #n` returns `#(factorial n)`. -/
abbrev factCall (f : Val) (n : Nat) : C :=
  Encoded.claim (L := level) full hl(v(&f) #(n))
    (fun v => Encoded.fact (v = hl_val(#(factorial n))))

/-- The cell of the factorial: `l` holds a value with its claims at every argument. -/
abbrev factCell (l : Loc) : Encoded level := makeCell l Nat factCall

/-- **`exchange l` is a known task**, from the handle of its cell: the client at the level of the
world (`FormulaClient.exchange_known`). -/
theorem exchange_known (l : Loc) :
    (taskCell l).handle NSet.univ ⊢ known (unitCall (exchange l) ()) :=
  FormulaClient.exchange_known level full rfl l

/-- **The factorial through the cell is known at every argument**, from the handle of the cell:
the recursive call is a claim of the global knowledge, run through the licence. -/
theorem factorial_known (l : Loc) (n : Nat) :
    (factCell l).handle NSet.univ ⊢ known (factCall (factV l) n) := by
  refine claims.known_intro_pure_step (S := domain) (J := ∅) (c := factCall (factV l) n)
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G hG => ?_
  change (factCell l).handle NSet.univ ⊢
    pwp domain (claims.dec G) (claims.iface ∅ G) ⊥ domain _
    (fun v => iprop(⌜v = hl_val(#(factorial n))⌝))
  hl_norm
  iintro #Hinv
  cases n with
  | zero =>
    hl_pures
    hl_value
    ipureintro
    rfl
  | succ k =>
    hl_pure
    isimp only [show decide (((k + 1 : Nat) : Int) = 0) = false from decide_eq_false (by omega)]
    hl_pures
    isimp only [show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega]
    hl_bind
    imod (factCell l).inv_acc hG (sub _) $$ Hinv with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
    iapply gwp_load $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iexists f
      isplitl [Hl]
      · iexact Hl
      · iexact Hf
    imodintro
    hl_bind
    iapply claims.gwp_run (G := G) (c := factCall f k) Iface.le_union_left
      (NSet.Subset.refl _) rfl
    isplitl []
    · iapply Hf $$ %k
    iintro %v
    isimp only [(Encoded.fact (L := level) (v = hl_val(#(factorial k)))).read G hG,
      Encoded.fact_pred]
    iintro %hv
    subst hv
    hl_pures
    hl_value
    ipureintro
    rw [factorial_succ, Int.natCast_mul]

/-- `exchange l` runs, as a weakest precondition at what is known (`FormulaClient.exchange_run`). -/
theorem exchange_run (l : Loc) :
    (taskCell l).handle NSet.univ ⊢ wp full hl(v(&(exchange l)) #()) (fun _ => iprop(True)) :=
  FormulaClient.exchange_run level full rfl l

/-- The factorial runs, as a weakest precondition at what is known. -/
theorem factorial_run (l : Loc) (n : Nat) :
    (factCell l).handle NSet.univ ⊢ wp full hl(v(&(factV l)) #(n))
      (fun v => iprop(⌜v = hl_val(#(factorial n))⌝)) :=
  (factorial_known l n).trans (Encoded.execute _ _ _)

/-- **Allocate the cell of the factorial**, at what is known, from a body that uses its handle. -/
theorem install_fact (l : Loc) :
    l ↦ factV l ⊢
      fupd domain (claims.dec known) domain domain ((factCell l).handle NSet.univ) := by
  iintro Hl
  iapply (factCell l).inv_alloc_self level.global_known NSet.infinite_univ
  iintro #H
  iexists factV l
  isplitl [Hl]
  · iexact Hl
  · imodintro
    iintro %n
    iapply factorial_known l n
    iexact H

/-- **Call the content of the cell of the factorial**: the caller never sees the code in it. -/
theorem call_fact (l : Loc) (n : Nat) :
    (factCell l).handle NSet.univ ⊢ wp full hl((!#l) #(n))
      (fun v => iprop(⌜v = hl_val(#(factorial n))⌝)) := by
  show _ ⊢ pwp domain (claims.dec known) ∅ ⊥ domain _ _
  iintro #Hinv
  hl_bind
  imod (factCell l).inv_acc level.global_known (sub _) $$ Hinv with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists f
    isplitl [Hl]
    · iexact Hl
    · iexact Hf
  imodintro
  have exec : known (factCall f n) ⊢ wp full hl(v(&f) #(n))
      (fun v => iprop(⌜v = hl_val(#(factorial n))⌝)) := Encoded.execute _ _ _
  iapply exec
  iapply Hf $$ %n

/-- **The knot computes the factorial**: allocate a cell, store the factorial through the cell
into it, allocate its invariant and call its content at `#5`. -/
theorem factorial_main :
    ⊢ wp full KnotFactorial.main (fun v => iprop(⌜v = hl_val(#120)⌝)) := by
  show ⊢ pwp domain (claims.dec known) ∅ ⊥ domain KnotFactorial.main _
  unfold KnotFactorial.main
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  hl_bind
  rw [← KnotFactorial.factV_def]
  iapply gwp_store $$ Hl
  iintro Hl
  hl_pures
  imod install_fact l $$ Hl with Hinv
  have call : (factCell l).handle NSet.univ ⊢ wp full hl((!#l) #5)
      (fun v => iprop(⌜v = hl_val(#120)⌝)) := call_fact l 5
  iapply call
  iexact Hinv

/-- **From the empty heap, no thread gets stuck, and the main thread returns `#120`.** -/
theorem factorial_result (es : List Exp) (σ : State)
    (hsteps : ([KnotFactorial.main], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ e ∈ es, NotStuck (e, σ)) ∧ ∀ v, es.head? = some (ofVal v) → v = hl_val(#120) :=
  pwp_adequacy_heap (S := domain) (d := claims.dec known) (φ := fun v => v = hl_val(#120))
    factorial_main es σ hsteps

/-- `λ _, #()` is a known task (`FormulaClient.skip_known`). -/
theorem skip_known : ⊢ known (unitCall skipV ()) :=
  FormulaClient.skip_known level full

/-- **Run the occupant of the cell of tasks** (`FormulaClient.run_cell`). -/
theorem run_cell (l : Loc) :
    (taskCell l).handle NSet.univ ⊢ wp full hl((!#l) #()) (fun _ => iprop(True)) :=
  FormulaClient.run_cell level full rfl l

/-- **Allocate a cell, exchange once, run the occupant**, as a weakest precondition at what is
known (`FormulaClient.demo_closed`). -/
theorem demo_closed : ⊢ wp full Foundations.Callback.demo (fun _ => iprop(True)) :=
  FormulaClient.demo_closed level full rfl

/-- **The program is safe** from the empty heap: no thread ever gets stuck
(`FormulaClient.exchange_safe`). -/
theorem exchange_safe (es : List Exp) (σ : State)
    (hsteps : ([Foundations.Callback.demo], (default : State)) -·->ₜₚ* (es, σ)) :
    ∀ e ∈ es, NotStuck (e, σ) :=
  FormulaClient.exchange_safe level full rfl es σ hsteps

end Cells
end FormulaWorld
end NoStepIndex

end
