module

public import NoStepIndex.HeapLang.Lib.Assert

/-! # Unwrapping an option

Iris-Lean's `unwrap` (`Iris.HeapLang.Lib.Unwrap`). Its specification `unwrap_spec` is Iris-Lean's
written as a triple, with no later in the continuation. -/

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

theorem unwrap_spec (v : Val) : {{ True }} hl(&unwrap v(some(&v))) {{ RET v; True }} := by
  wp_start
  iintro %Φ - HΦ
  wp_lam
  wp_pures
  iapply HΦ $$ [//]

end HeapLang.Unwrap
end NoStepIndex

end
