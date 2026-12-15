module

public import NoStepIndex.Examples.ProgramLogic.Formula.World
public import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial

/-! # Landin's factorial through a cell of codes

The factorial of `Examples/ProgramLogic/Knowledge/KnotFactorial.lean` proved again at the world
of `Examples/ProgramLogic/Formula/World.lean` (`docs/two-foundations.md` §5): there the decoder of
the cell is written by hand, with its stratification and its equation at what is known; here the
cell is a code of the world (`makeCell`), whose reading is its meaning with no proof by its
author. The factorial through the cell is known from the handle of the cell (`factorial_known`),
the cell is allocated from a body that uses its own handle (`install_fact`), and from the empty
heap the knot returns `#120` (`factorial_result`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Formula.Factorial
open Formula.World
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Knowledge.KnotFactorial (factorial factorial_succ factV)

/-- The claim of the factorial: the call `f #n` returns `#(factorial n)`. -/
abbrev factCall (f : Val) (n : Nat) : C :=
  Encoded.claim (L := level) full hl(v(&f) #(n))
    (fun v => Encoded.fact (v = hl_val(#(factorial n))))

/-- The cell of the factorial: `l` holds a value with its claims at every argument. -/
abbrev factCell (l : Loc) : Encoded level := makeCell l Nat factCall

/-- The factorial through the cell is known at every argument, from the handle of the cell: the
recursive call is a claim of the global knowledge, run through the licence. -/
theorem factorial_known (l : Loc) (n : Nat) :
    (factCell l).handle NSet.univ ⊢ World.known (factCall (factV l) n) := by
  refine claims.known_intro_pure_step (S := domain) (c := factCall (factV l) n)
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G _ => ?_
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
    hl_pures
    hl_bind
    imod (factCell l).inv_acc G (sub _) $$ Hinv with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
    iapply gwp_load $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iexists f
      isplitl [Hl]
      · iexact Hl
      · iexact Hf
    imodintro
    hl_bind
    iapply claims.gwp_run (G := G) (c := factCall f k) CallSpec.le_union_left
      (NSet.Subset.refl _) rfl
    isplitl []
    · iapply Hf $$ %k
    iintro %v
    isimp only [(Encoded.fact (L := level) (v = hl_val(#(factorial k)))).read G,
      Encoded.fact_pred]
    iintro %hv
    subst hv
    hl_pures
    hl_value
    ipureintro
    rw [factorial_succ, Int.natCast_mul]

theorem install_fact (l : Loc) :
    l ↦ factV l ⊢
      fupd domain (claims.dec World.known) domain domain ((factCell l).handle NSet.univ) := by
  iintro Hl
  iapply (factCell l).inv_alloc_self World.known NSet.infinite_univ
  iintro #H
  iexists factV l
  isplitl [Hl]
  · iexact Hl
  · imodintro
    iintro %n
    iapply factorial_known l n
    iexact H

theorem call_fact (l : Loc) (n : Nat) :
    (factCell l).handle NSet.univ ⊢ wp full hl((!#l) #(n))
      (fun v => iprop(⌜v = hl_val(#(factorial n))⌝)) := by
  iintro #Hinv
  hl_bind
  imod (factCell l).inv_acc World.known (sub _) $$ Hinv with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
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

theorem factorial_main :
    ⊢ wp full Knowledge.KnotFactorial.main (fun v => iprop(⌜v = hl_val(#120)⌝)) := by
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

/-- From the empty heap, no thread gets stuck, and the main thread returns `#120`. -/
theorem factorial_result (es : List Exp) (σ : State)
    (hsteps : ([Knowledge.KnotFactorial.main], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ e ∈ es, NotStuck (e, σ)) ∧ ∀ v, es.head? = some (ofVal v) → v = hl_val(#120) :=
  pwp_adequacy_heap (S := domain) (d := claims.dec World.known) (φ := fun v => v = hl_val(#120))
    factorial_main es σ hsteps

end Formula.Factorial
end NoStepIndex

end

end
