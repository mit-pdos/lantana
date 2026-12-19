module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # A boolean chosen by a race

Iris-Lean's `nondetBool` (`Iris.HeapLang.Lib.NondetBool`), whose result depends on the schedule of
two threads; they share its cell through the invariant `∃ b : Bool, l ↦ #b`. Its specification
is `nondetBool_spec`, Iris-Lean's `nondetBool.spec`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.NondetBool
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open scoped Sig

/-- A cell at `#true`, a thread that stores `#false` in it, and a read of the cell. -/
def nondetBool : Val := hl_val(λ _, let l := ref(#true); fork(l ← #false); !l)

/-- The namespace of the invariant of the cell. -/
abbrev nondetBoolN : Namespace := nroot.@"nondet_bool"

variable {S : Sig}

theorem nondetBool_spec :
    {{ True }} hl(&nondetBool #()) {{ (b : Bool), RET hl_val(#b); True }} := by
  wp_start
  iintro %Φ - HΦ
  wp_lam
  wp_alloc l with Hl
  wp_pures
  imod Sig.inv_alloc nondetBoolN code(∃ b : Bool, l ↦ hl_val(#b)) $$ [$Hl] with #Hinv
  wp_fork
  · iinv Hinv with ⟨%b, Hl⟩
    wp_store
    iframe
  · wp_pures
    iinv Hinv with ⟨%b, Hl⟩
    wp_load
    iintro !> {$Hl}
    iapply HΦ $$ [//]

end HeapLang.NondetBool
end NoStepIndex

end
