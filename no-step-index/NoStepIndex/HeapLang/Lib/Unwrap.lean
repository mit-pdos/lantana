module

public import NoStepIndex.HeapLang.Lib.Assert

/-! # Unwrapping an option

Iris-Lean's `unwrap` (`Iris.HeapLang.Lib.Unwrap`) at a signature `S`: `unwrap o` returns `v`
when `o` is `some(v)`, and fails the assertion `assert(#false)` (`HeapLang/Lib/Assert.lean`) when
`o` is `none()`, so a safe program never unwraps `none()`. Its specification is Iris-Lean's
`unwrap_spec`, `▷ Φ v ⊢ WP unwrap (some v) {{ Φ }}`, written as the triple it is, with no later
in the continuation.

## Main statements
`unwrap_spec` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.Unwrap
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open scoped Sig

/-- Return the value of `some(v)`; fail the assertion at `none()`. -/
def unwrap : Val := hl_val(λ o, match o with | none() => assert(#false) | some(v) => v)

variable {S : Sig}

/-- Unwrapping `some(v)` returns `v`. -/
theorem unwrap_spec (v : Val) : {{ True }} hl(v(&unwrap) v(some(&v))) {{ RET v; True }} := by
  wp_start
  iintro %Φ - HΦ
  wp_lam
  wp_pures
  iapply HΦ $$ [//]

end HeapLang.Unwrap
end NoStepIndex

end
