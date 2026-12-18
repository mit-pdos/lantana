module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # The minimum and the maximum of two integers

Iris-Lean's arithmetic functions (`Iris.HeapLang.Lib.Arith`) at a signature `S`: `minimum` and
`maximum`, with their specifications at the integers and at the natural numbers. Iris-Lean's
`minimum_spec`, `▷ Φ #(min m n) -∗ WP minimum #m #n @ s; E {{ Φ }}`, is written as the triple it
is, `{{ True }} minimum #m #n @ E {{ RET #(min m n); True }}`, at every mask, with no later in the
continuation and no `Stuckness` argument; the same for the three others. The proofs are
Iris-Lean's, by cases on the test, which `wp_pures` decides from the hypothesis of the case where
Iris-Lean rewrites it with `decide_eq_true`. Iris-Lean's file has no loop and no total
specification, nor has this one.

## Main statements
`minimum_spec`, `minimum_spec_nat`, `maximum_spec`, `maximum_spec_nat` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.Arith
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open scoped Sig

/-- The lesser of two integers. -/
def minimum : Val := hl_val(λ m n, if m < n then m else n)

/-- The greater of two integers. -/
def maximum : Val := hl_val(λ m n, if m < n then n else m)

variable {S : Sig}

/-- `minimum` returns the lesser of two integers. -/
theorem minimum_spec (E : NSet Name) (m n : Int) :
    {{ True }} hl(v(&minimum) #m #n) @ E {{ RET hl_val(#(min m n : Int)); True }} := by
  wp_start
  iintro %Φ - HΦ
  wp_lam
  by_cases h : m < n
  · wp_pures
    rw [Int.min_eq_left (by omega)]
    iapply HΦ $$ [//]
  · wp_pures
    rw [Int.min_eq_right (by omega)]
    iapply HΦ $$ [//]

/-- `minimum` returns the lesser of two natural numbers. -/
theorem minimum_spec_nat (E : NSet Name) (m n : Nat) :
    {{ True }} hl(v(&minimum) #m #n) @ E {{ RET hl_val(#(min m n : Nat)); True }} := by
  wp_start
  iintro %Φ - HΦ
  wp_apply minimum_spec
  rw [show min (m : Int) n = (min m n : Nat) by omega]
  iexact HΦ

/-- `maximum` returns the greater of two integers. -/
theorem maximum_spec (E : NSet Name) (m n : Int) :
    {{ True }} hl(v(&maximum) #m #n) @ E {{ RET hl_val(#(max m n : Int)); True }} := by
  wp_start
  iintro %Φ - HΦ
  wp_lam
  by_cases h : m < n
  · wp_pures
    rw [Int.max_eq_right (by omega)]
    iapply HΦ $$ [//]
  · wp_pures
    rw [Int.max_eq_left (by omega)]
    iapply HΦ $$ [//]

/-- `maximum` returns the greater of two natural numbers. -/
theorem maximum_spec_nat (E : NSet Name) (m n : Nat) :
    {{ True }} hl(v(&maximum) #m #n) @ E {{ RET hl_val(#(max m n : Nat)); True }} := by
  wp_start
  iintro %Φ - HΦ
  wp_apply maximum_spec
  rw [show max (m : Int) n = (max m n : Nat) by omega]
  iexact HΦ

end HeapLang.Arith
end NoStepIndex

end
