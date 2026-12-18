module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # A boolean chosen by a race

Iris-Lean's `nondetBool` (`Iris.HeapLang.Lib.NondetBool`) at a signature `S`: it allocates a cell at
`#true`, forks a thread that stores `#false` in it, and reads the cell, so the boolean it returns
depends on which thread runs first. Its specification is Iris-Lean's: it returns a boolean
(`nondetBool_spec`). The proof is Iris-Lean's: the cell is shared by the two threads through the
invariant `inv nondetBoolN (∃ b : Bool, l ↦ #b)`, which each thread opens around its access.

Beside Iris-Lean's file: `nondetBool` and its specification live in the namespace
`HeapLang.NondetBool`, as the other libraries, where Iris-Lean puts them in `Iris.HeapLang`; the
specification is named `nondetBool_spec`, as the specifications of the other libraries, where
Iris-Lean writes `nondetBool.spec`; the namespace of the invariant is a constant, `nondetBoolN`,
where Iris-Lean writes the name literal `rnd`; the body of the invariant is a code, written
`code(…)` where Iris-Lean writes `iprop(…)`; it opens to the cell with no later to strip (no `>` in
the pattern); the forked thread is the first goal of `wp_fork` and the rest of the program the
second, where Iris-Lean's `wp_apply wp_fork` has the rest first.

## Main statements
`nondetBool_spec` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.NondetBool
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open scoped Sig

/-- A boolean chosen by a race: a cell at `#true`, a thread that stores `#false` in it, and a read
of the cell. -/
def nondetBool : Val := hl_val(λ _, let l := ref(#true); fork(l ← #false); !l)

/-- The namespace of the invariant of the cell. -/
abbrev nondetBoolN : Namespace := nroot.@"nondet_bool"

variable {S : Sig}

/-- `nondetBool` returns a boolean. -/
theorem nondetBool_spec :
    {{ True }} hl(v(&nondetBool) #()) {{ (b : Bool), RET hl_val(#b); True }} := by
  wp_start
  iintro %Φ - HΦ
  wp_lam
  wp_alloc l with Hl
  wp_pures
  imod Sig.inv_alloc nondetBoolN code(∃ b : Bool, l ↦ hl_val(#b)) $$ [$Hl] with #Hinv
  wp_fork
  · iinv Hinv with ⟨%b, Hl⟩ Hclose
    wp_store
    imod Hclose $$ [$Hl]
    itrivial
  · wp_pures
    iinv Hinv with ⟨%b, Hl⟩ Hclose
    wp_load
    imod Hclose $$ [$Hl]
    iapply HΦ $$ [//]

end HeapLang.NondetBool
end NoStepIndex

end
