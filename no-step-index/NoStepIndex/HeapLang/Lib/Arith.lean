module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # The minimum and the maximum of two integers

Iris-Lean's `minimum` and `maximum` (`Iris.HeapLang.Lib.Arith`), at the integers and at the natural
numbers. Iris-Lean's specifications, weakest preconditions with a later in the continuation, are
written as the triples they are, with no later.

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

theorem minimum_spec (E : NSet Name) (m n : Int) :
    {{ True }} hl(&minimum #m #n) @ E {{ RET hl_val(#(min m n : Int)); True }} := by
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

theorem minimum_spec_nat (E : NSet Name) (m n : Nat) :
    {{ True }} hl(&minimum #m #n) @ E {{ RET hl_val(#(min m n : Nat)); True }} := by
  wp_start
  iintro %Φ - HΦ
  wp_apply minimum_spec
  rw [show min (m : Int) n = (min m n : Nat) by omega]
  iexact HΦ

theorem maximum_spec (E : NSet Name) (m n : Int) :
    {{ True }} hl(&maximum #m #n) @ E {{ RET hl_val(#(max m n : Int)); True }} := by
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

theorem maximum_spec_nat (E : NSet Name) (m n : Nat) :
    {{ True }} hl(&maximum #m #n) @ E {{ RET hl_val(#(max m n : Nat)); True }} := by
  wp_start
  iintro %Φ - HΦ
  wp_apply maximum_spec
  rw [show max (m : Int) n = (max m n : Nat) by omega]
  iexact HΦ

end HeapLang.Arith
end NoStepIndex

end
