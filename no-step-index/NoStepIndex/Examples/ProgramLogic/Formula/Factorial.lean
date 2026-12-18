module

public import NoStepIndex.Examples.ProgramLogic.Formula.World
public import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial

/-! # Landin's factorial through a cell of codes

The program `Knowledge.KnotFactorial.main` of `Examples/ProgramLogic/Knowledge/KnotFactorial.lean`
proved again at the world of `Examples/ProgramLogic/Formula/World.lean`
(`docs/two-foundations.md` §5): there the interpretation of the cell is written by hand, with its
stratification and its equation at what is known; here the cell is a code of the world
(`makeCell`), whose reading is its meaning with no proof by its author. The factorial through the
cell is known from the handle of the cell (`factorial_known`), the cell is allocated from a body
that uses its own handle (`install_fact`), and from every state the knot returns `#120`
(`factorial_safe`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.Factorial
open Formula.World Iris.Std.LawfulSet
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Knowledge.KnotFactorial (factorial factorial_succ fact)

/-- The claim of the factorial: the call `f #n` returns `#(factorial n)`. -/
abbrev factClaim (f : Val) (n : Nat) : CallClaim :=
  World.callClaim NSet.univ hl(v(&f) #(n)) fun v => Code.pure (v = hl_val(#(factorial n)))

/-- The cell of the factorial: `l` holds a value with its claims at every argument. -/
abbrev factCell (l : Loc) : Code level := makeCell l Nat factClaim

/-- The factorial through the cell is known at every argument, from the handle of the cell: the
recursive call is a claim of the generated knowledge, run through the licence. -/
theorem factorial_known (l : Loc) (n : Nat) :
    (factCell l).handle NSet.univ ⊢ World.known (factClaim (fact l) n) := by
  refine theory.known_intro_pure_step purePrimStep_beta fun G _ => ?_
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
    imod (factCell l).handle_acc G (NSet.subset_univ _) $$ Hinv
        with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
    iapply gwp_load $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iexists f
      isplitl [Hl]
      · iexact Hl
      · iexact Hf
    imodintro
    wp_bind
    iapply gwp_run (E := NSet.univ) (e := hl(v(&f) #(k))) CallSpec.le_union_left
      subset_refl rfl
    isplitl []
    · iapply Hf $$ %k
    iintro %v
    iintro %hv
    subst hv
    wp_pures
    ipureintro
    rw [factorial_succ, Int.natCast_mul]

theorem install_fact (l : Loc) :
    l ↦ fact l ⊢ fupd level.bound (level.dec World.known) NSet.univ NSet.univ
      ((factCell l).handle NSet.univ) := by
  iintro Hl
  iapply (factCell l).handle_alloc_self World.known NSet.univ
  iintro #H
  iexists fact l
  isplitl [Hl]
  · iexact Hl
  · imodintro
    iintro %n
    iapply factorial_known l n $$ H

theorem call_fact (l : Loc) (n : Nat) :
    (factCell l).handle NSet.univ ⊢ wp NSet.univ hl((!#l) #(n))
      (fun v => iprop(⌜v = hl_val(#(factorial n))⌝)) := by
  iintro #Hinv
  wp_bind
  imod (factCell l).handle_acc World.known (NSet.subset_univ _) $$ Hinv
      with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists f
    isplitl [Hl]
    · iexact Hl
    · iexact Hf
  imodintro
  iapply theory.known_wp NSet.univ _ fun v =>
    Code.pure (v = hl_val(#(factorial n)))
  iapply Hf $$ %n

theorem factorial_main :
    ⊢ wp NSet.univ Knowledge.KnotFactorial.main (fun v => iprop(⌜v = hl_val(#120)⌝)) := by
  unfold Knowledge.KnotFactorial.main
  wp_bind
  iapply gwp_alloc
  iintro %l Hl
  wp_pures
  wp_bind
  rw [← Knowledge.KnotFactorial.fact_def]
  iapply gwp_store $$ Hl
  iintro Hl
  wp_pures
  imod install_fact l $$ Hl with Hinv
  have call : (factCell l).handle NSet.univ ⊢ wp NSet.univ hl((!#l) #5)
      (fun v => iprop(⌜v = hl_val(#120)⌝)) := call_fact l 5
  iapply call $$ Hinv

/-- From every state, no thread gets stuck, and the main thread returns `#120`. -/
theorem factorial_safe (σ : State) :
    Adequate Knowledge.KnotFactorial.main σ (fun v => v = hl_val(#120)) :=
  pwp_adequacy_heap factorial_main

end Formula.Factorial
end NoStepIndex

end
