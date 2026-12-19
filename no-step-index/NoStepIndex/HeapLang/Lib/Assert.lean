module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # Assertions

Iris-Lean's assertion (`Iris.HeapLang.Lib.Assert`): `assert(e)` (`Exp.assert`) runs `e`, goes on
with `#()` when it returns `#true` and is stuck otherwise. Its rule is Iris-Lean's `wp_assert`,
with no later before the postcondition; the total weakest precondition has the same rule.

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

theorem wp_assert (E : NSet Name) (Φ : Val → S.iProp) (e : Exp) :
    ⊢ WP e @ G ; E {{ v, ⌜v = hl_val(#true)⌝ ∧ Φ hl_val(#()) }} -∗
      WP hl(assert(&e)) @ G ; E {{ Φ }} := by
  iintro HΦ
  unfold Exp.assert
  wp_apply Sig.wp_wand $$ HΦ with %v ⟨%rfl, HΦ⟩
  wp_if
  iexact HΦ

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
