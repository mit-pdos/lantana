module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # Assertions

Iris-Lean's assertion (`Iris.HeapLang.Lib.Assert`) at a signature `S`: `assert(e)`, HeapLang's
derived form `Exp.assert`, is `if e then #() else` a stuck expression, so it runs `e` and goes
on with `#()` when `e` returns `#true`. Its rule is Iris-Lean's `wp_assert`: the weakest
precondition of `e` whose postcondition says that `e` returns `#true` and gives the
postcondition of the assertion at `#()`. The total weakest precondition has the same rule,
`twp_assert`, which Rocq Iris has beside `wp_assert` and Iris-Lean does not.

Beside Iris-Lean's rule: it is stated at a knowledge `G`, the weakest precondition of a signature
(`HeapLang/Sig/Basic.lean`); the postcondition at `#()` has no later, as there is no step index;
there is no `Stuckness` argument, as the weakest precondition of this logic is the one that does
not get stuck.

## Main statements
`wp_assert`, `twp_assert` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.Assert
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Exp Val)
open HeapLangNotation
open scoped Sig

variable {S : Sig} {G : S.Know}

/-- An assertion runs `e`, which must return `#true`, and returns `#()`. -/
theorem wp_assert (E : NSet Name) (Φ : Val → S.iProp) (e : Exp) :
    ⊢ WP e @ G ; E {{ v, ⌜v = hl_val(#true)⌝ ∧ Φ hl_val(#()) }} -∗
      WP hl(assert(&e)) @ G ; E {{ Φ }} := by
  iintro HΦ
  unfold Exp.assert
  wp_apply Sig.wp_wand $$ HΦ with %v ⟨%rfl, HΦ⟩
  wp_if
  iexact HΦ

/-- An assertion runs `e`, which must return `#true`, returns `#()` and terminates if `e`
does. -/
theorem twp_assert (E : NSet Name) (Φ : Val → S.iProp) (e : Exp) :
    ⊢ WP e @ G ; E [{ v, ⌜v = hl_val(#true)⌝ ∧ Φ hl_val(#()) }] -∗
      WP hl(assert(&e)) @ G ; E [{ Φ }] := by
  iintro HΦ
  unfold Exp.assert
  wp_apply Sig.twp_wand $$ HΦ with %v ⟨%rfl, HΦ⟩
  wp_if
  iexact HΦ

end HeapLang.Assert
end NoStepIndex

end
