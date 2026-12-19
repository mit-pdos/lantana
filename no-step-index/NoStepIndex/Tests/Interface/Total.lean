module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # A total triple at every signature

The total weakest precondition of a signature, `WP e @ G ; E [{ v, Q }]` at a knowledge and
`WP e @ E [{ v, Q }]` at what is known, takes the same notation and tactics as the partial one: a
countdown loop by induction, as a total triple at every knowledge (`countdown_spec`). It
terminates from every state that holds a natural number at its cell
(`Tests/Interface/Adequacy.lean`); a total proof that opens an invariant around each access is the
library `HeapLang/Lib/LandinsKnot.lean`, and the case studies `Examples/EvenOdd.lean` and
`Examples/LandinsKnot.lean` terminate from every state.

## Main statements
`countdown_spec` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Total
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

variable {S : Sig}

/-! ## A countdown loop -/

/-- Count the cell `l` down to zero. -/
def countdown : Val :=
  hl_val(rec f l := let n := !l; if n = #0 then #() else (l ← n - #1; f l))

/-- At every signature, knowledge and mask, the countdown from `n` terminates with the cell at
`0`, by induction on `n`. -/
theorem countdown_spec {E : NSet Name} (n : Nat) (l : Loc) :
    [{ l ↦# (n : Int) }] hl(v(&countdown) #l) @ E [{ RET hl_val(#()); l ↦# (0 : Int) }] := by
  wp_start
  induction n with
  | zero =>
    iintro %Φ Hl HΦ
    wp_rec
    wp_load
    wp_pures
    iapply HΦ $$ Hl
  | succ k ih =>
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    iintro %Φ Hl HΦ
    wp_rec
    wp_load
    wp_pures
    isimp only [hdec]
    wp_store
    wp_pures
    iapply ih $$ Hl HΦ

end Tests.Interface.Total
end NoStepIndex

end
