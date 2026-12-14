import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.Examples.ProgramLogic.Formula.Client
import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial

/-! # Landin's factorial through a cell of codes, and the callback at the world

Landin's knot computing the factorial (`factV`,
`Examples/ProgramLogic/Knowledge/KnotFactorial.lean`) at the HeapLang world of the formula
language (`Examples/ProgramLogic/Formula/World.lean`, `docs/two-foundations.md` §5). It is the
factorial of `KnotFactorial.lean` proved again on codes: there the decoder of the cell is written
by hand, with its stratification and its equation at what is known; here the cell is a code of
the world (`makeCell`), whose reading is stratified and is its meaning at every global knowledge
with no proof by its author.

**The factorial.** The claim `factCall f n` is about the call `f #n` at the full mask, with the
postcondition `v = #(factorial n)`, a code of a fact; the cell `factCell l` holds a value with its
claims at every argument. The factorial through the cell is known at every argument from the
handle of the cell (`factorial_known`): the recursive call is a claim of the global knowledge, run
through the licence, whose postcondition is read back by its code (`Encoded.fact_pred`). The cell
is allocated from a body that uses its own handle (`install_fact`, by `Encoded.inv_alloc_self`),
its caller never sees the code in it (`call_fact`), and from the empty heap the knot returns
`#120` (`factorial_result`).

**The callback at the world.** The callback that stores itself, proved once at an abstract
signature (`Examples/ProgramLogic/Formula/Client.lean`), at the level of the world and its full
mask: the cell of tasks `taskCell l` is the cell of the world with the claim of a task (`task`);
`exchange l` is a known task from the handle of its cell (`exchange_known`, which
`Examples/ProgramLogic/Modules/QueueLink.lean` puts into a queue), and the program that allocates
a cell, exchanges once and runs the occupant is safe from the empty heap (`exchange_safe`).

| Statement | Here |
|---|---|
| the claim of the factorial, its cell | `factCall`, `factCell` |
| the factorial through the cell is known at every argument | `factorial_known` |
| allocate the cell of the factorial, from a body that uses the handle | `install_fact` |
| call the content of the cell | `call_fact` |
| the knot computes `120` from the empty heap | `factorial_main`, `factorial_result` |
| the cell of tasks | `taskCell` |
| `exchange l` is a known task, from the handle | `exchange_known` |
| allocate a cell, exchange once, run the occupant: safe | `exchange_safe` | -/

noncomputable section

namespace NoStepIndex
namespace Formula.Factorial
open Formula.World
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Foundations.Callback (exchange)
open Knowledge.KnotFactorial (factorial factorial_succ factV)

/-- The claim of the factorial: the call `f #n` returns `#(factorial n)`. -/
abbrev factCall (f : Val) (n : Nat) : C :=
  Encoded.claim (L := level) full hl(v(&f) #(n))
    (fun v => Encoded.fact (v = hl_val(#(factorial n))))

/-- The cell of the factorial: `l` holds a value with its claims at every argument. -/
abbrev factCell (l : Loc) : Encoded level := makeCell l Nat factCall

/-- The cell of tasks: `l` holds a value with the persistent claim of a task about it. -/
abbrev taskCell (l : Loc) : Encoded level := makeCell l Unit fun f _ => task f hl_val(#())

/-- **The factorial through the cell is known at every argument**, from the handle of the cell:
the recursive call is a claim of the global knowledge, run through the licence. -/
theorem factorial_known (l : Loc) (n : Nat) :
    (factCell l).handle NSet.univ ⊢ World.known (factCall (factV l) n) := by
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

/-- **Allocate the cell of the factorial**, at what is known, from a body that uses its handle. -/
theorem install_fact (l : Loc) :
    l ↦ factV l ⊢
      fupd domain (claims.dec World.known) domain domain ((factCell l).handle NSet.univ) := by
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
  show _ ⊢ pwp domain (claims.dec World.known) ∅ ⊥ domain _ _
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
  have exec : World.known (factCall f n) ⊢ wp full hl(v(&f) #(n))
      (fun v => iprop(⌜v = hl_val(#(factorial n))⌝)) := Encoded.execute _ _ _
  iapply exec
  iapply Hf $$ %n

/-- **The knot computes the factorial**: allocate a cell, store the factorial through the cell
into it, allocate its invariant and call its content at `#5`. -/
theorem factorial_main :
    ⊢ wp full Knowledge.KnotFactorial.main (fun v => iprop(⌜v = hl_val(#120)⌝)) := by
  show ⊢ pwp domain (claims.dec World.known) ∅ ⊥ domain Knowledge.KnotFactorial.main _
  unfold Knowledge.KnotFactorial.main
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  hl_bind
  rw [← Knowledge.KnotFactorial.factV_def]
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
    (hsteps : ([Knowledge.KnotFactorial.main], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ e ∈ es, NotStuck (e, σ)) ∧ ∀ v, es.head? = some (ofVal v) → v = hl_val(#120) :=
  pwp_adequacy_heap (S := domain) (d := claims.dec World.known) (φ := fun v => v = hl_val(#120))
    factorial_main es σ hsteps

/-- **`exchange l` is a known task**, from the handle of its cell: the client at the level of the
world (`Client.exchange_known`). -/
theorem exchange_known (l : Loc) :
    (taskCell l).handle NSet.univ ⊢ World.known (task (exchange l) hl_val(#())) :=
  Client.exchange_known level full rfl l

/-- **The program is safe** from the empty heap: no thread ever gets stuck
(`Client.exchange_safe`, at the level of the world). -/
theorem exchange_safe (es : List Exp) (σ : State)
    (hsteps : ([Foundations.Callback.demo], (default : State)) -·->ₜₚ* (es, σ)) :
    ∀ e ∈ es, NotStuck (e, σ) :=
  Client.exchange_safe level full rfl es σ hsteps

end Formula.Factorial
end NoStepIndex

end
