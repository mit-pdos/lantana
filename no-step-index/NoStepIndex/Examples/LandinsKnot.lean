module

public import NoStepIndex.HeapLang.Lib.LandinsKnot
public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Sig.Standard

/-! # The factorial by Landin's knot

Landin's knot (`HeapLang/Lib/LandinsKnot.lean`) ties the functional of the factorial, `factF`,
whose recursive call is the function it is given; `main` is the knot at `5`. The argument is a
natural number `n` (the value `arg n`), and the postcondition the code of
`⌜v = #(factorial n)⌝`.

- Partial correctness: the functional gives the factorial at `n` from a function of which the
  knowledge holds the claims that it gives it at every argument (`factF_spec`), with no induction
  on `n`; so the knot returns `120` (`main_wp`), from every state (`main_adequate`, at
  `heapSig`).
- Total correctness: the functional gives the factorial at `n`, and terminates, from a function
  that does so below `n` (`factF_total_spec`), the measure being `n` itself; so the knot returns
  `120` and terminates (`main_twp`), from every state (`main_terminates`).

## Main statements
`main_wp`, `main_adequate`, `main_twp`, `main_terminates` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.LandinsKnot
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val State)
open HeapLangNotation
open scoped Sig
open HeapLang.LandinsKnot

/-- The factorial. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The functional of the factorial: from a function `f` for the factorial below `n`, the
factorial at `n`. -/
def factF : Val := hl_val(λ f n, if n = #0 then #1 else n * f (n - #1))

variable {S : Sig}

/-- The argument `n`. -/
abbrev arg (n : Nat) : Val := hl_val(#(n : Int))

/-- The functional computes the factorial at `n` from a function of which the knowledge `G` holds
the claims that it computes it at every argument. -/
theorem factF_spec {G : S.Know} (f : Val) (n : Nat) :
    {{ □ ∀ n', known[G](WP hl(v(&f) v(&(arg n'))) {{ v, ⌜v = hl_val(#(factorial n' : Int))⌝ }}) }}
      hl(v(&factF) v(&f) v(&(arg n))) @ G ; ⊤
    {{ v, RET v; ⌜v = hl_val(#(factorial n : Int))⌝ }} := by
  wp_start
  iintro %Φ #Hf HΦ
  unfold factF
  wp_rec
  cases n with
  | zero =>
    wp_pures
    iapply HΦ
    ipureintro; rfl
  | succ k =>
    have htest : decide (((k + 1 : Nat) : Int) = 0) = false := decide_eq_false (by omega)
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    wp_pures
    isimp only [htest]
    wp_pures
    isimp only [hdec]
    ihave Hk := Hf $$ %k
    wp_apply Sig.known_wp $$ Hk with %v %hv
    subst hv
    wp_pures
    iapply HΦ
    ipureintro
    rw [factorial, Int.natCast_mul]

/-- The knot of the functional, at `5`. -/
def main : Exp := hl(v(&landinsKnot) v(&factF) #5)

/-- The knot computes the factorial. -/
theorem main_wp : ⊢ WP main {{ v, ⌜v = hl_val(#120)⌝ }} := by
  unfold main
  wp_apply landinsKnot_spec arg (fun n v => ↑iprop(⌜v = hl_val(#(factorial n : Int))⌝)) factF
    factF_spec 5
  · itrivial
  · iintro %v %hv
    ipureintro
    exact hv

/-- From every state, the knot is safe and returns `120`. -/
theorem main_adequate (σ : State) : Adequate main σ (fun v => v = hl_val(#120)) :=
  Sig.wp_adequacy (main_wp (S := heapSig)) σ

/-! ## Termination -/

/-- The functional computes the factorial at `n` from a function that computes it below `n`, and
terminates. -/
theorem factF_total_spec {G : S.Know} (f : Val) (n : Nat) :
    [{ □ ∀ n' (Ψ : Val → S.iProp), ⌜n' < n⌝ -∗
        (∀ v, ⌜v = hl_val(#(factorial n' : Int))⌝ -∗ Ψ v) -∗
        WP hl(v(&f) v(&(arg n'))) @ G ; ⊤ [{ Ψ }] }]
      hl(v(&factF) v(&f) v(&(arg n))) @ G ; ⊤
    [{ v, RET v; ⌜v = hl_val(#(factorial n : Int))⌝ }] := by
  wp_start
  iintro %Φ #Hf HΦ
  unfold factF
  wp_rec
  cases n with
  | zero =>
    wp_pures
    iapply HΦ
    ipureintro; rfl
  | succ k =>
    have htest : decide (((k + 1 : Nat) : Int) = 0) = false := decide_eq_false (by omega)
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    wp_pures
    isimp only [htest]
    wp_pures
    isimp only [hdec]
    wp_apply Hf with %v %hv
    · ipureintro; exact Nat.lt_succ_self k
    subst hv
    wp_pures
    iapply HΦ
    ipureintro
    rw [factorial, Int.natCast_mul]

/-- The knot computes the factorial and terminates. -/
theorem main_twp : ⊢ WP main [{ v, ⌜v = hl_val(#120)⌝ }] := by
  unfold main
  wp_apply landinsKnot_total_spec arg id
    (fun n v => ↑iprop(⌜v = hl_val(#(factorial n : Int))⌝)) factF factF_total_spec 5
  · itrivial
  · iintro %v %hv
    ipureintro
    exact hv

/-- From every state, the knot terminates. -/
theorem main_terminates (σ : State) : Relation.StronglyNormalizing ErasedStep ([main], σ) :=
  Sig.twp_total (main_twp (S := heapSig)) σ

end Examples.LandinsKnot
end NoStepIndex

end
