module

public import NoStepIndex.HeapLang.Lib.LandinsKnot
public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Sig.Standard

/-! # The factorial by Landin's knot

Landin's knot (`HeapLang/Lib/LandinsKnot.lean`) ties the functional of the factorial, `factF`,
whose recursive call is the function it is given; `main` is the knot at `5`. The precondition is
that the argument is a natural number (`natPre`), the postcondition that the result is its
factorial (`factPost`), codes written as the propositions they mean.

- Partial correctness: the functional gives the factorial at a natural number from a function of
  which the knowledge holds the claims at every argument (`factF_spec`), with no induction on the
  number; so the knot returns `120` (`main_wp`), from every state (`main_adequate`, at
  `heapSig`).
- Total correctness: the functional gives the factorial at a natural number, and terminates, from
  a function that does so at the smaller numbers (`factF_total_spec`), the measure being the
  number (`natOf`); so the knot returns `120` and terminates (`main_twp`), from every state
  (`main_terminates`).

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

/-- The precondition of the factorial: the argument is a natural number. -/
abbrev natPre (v : Val) : S.Code :=
  code(⌜∃ n : Nat, v = hl_val(#(n : Int))⌝)

/-- The postcondition of the factorial: at a natural number, the result is its factorial. -/
abbrev factPost (u v : Val) : S.Code :=
  code(⌜∀ n : Nat, v = hl_val(#(n : Int)) → u = hl_val(#(factorial n : Int))⌝)

/-- Two natural numbers whose values are equal are equal. -/
theorem eq_of_val_eq {m n : Nat} (h : hl_val(#(m : Int)) = hl_val(#(n : Int))) : m = n := by
  simp at h
  omega

/-- The functional computes the factorial at a natural number from a function of which the
knowledge `G` holds the claims at every argument. -/
theorem factF_spec {G : S.Know} (f v : Val) :
    {{ (□ ∀ v', known[G]({{ natPre v' }} hl(v(&f) v(&v')) {{ u, factPost u v' }})) ∗
        ⌜∃ n : Nat, v = hl_val(#(n : Int))⌝ }}
      hl(v(&factF) v(&f) v(&v)) @ G ; ⊤
    {{ u, RET u; ⌜∀ n : Nat, v = hl_val(#(n : Int)) → u = hl_val(#(factorial n : Int))⌝ }} := by
  wp_start
  iintro %Φ ⟨#Hf, %hv⟩ HΦ
  obtain ⟨n, rfl⟩ := hv
  unfold factF
  wp_rec
  cases n with
  | zero =>
    wp_pures
    iapply HΦ
    ipureintro
    intro m hm
    obtain rfl := eq_of_val_eq hm
    rfl
  | succ k =>
    have htest : decide (((k + 1 : Nat) : Int) = 0) = false := decide_eq_false (by omega)
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    wp_pures
    isimp only [htest]
    wp_pures
    isimp only [hdec]
    ihave Hk := Hf $$ %hl_val(#(k : Int))
    wp_apply Sig.known_wp_triple $$ Hk [] with %u %hu
    · ipureintro
      exact ⟨k, rfl⟩
    obtain rfl := hu k rfl
    wp_pures
    iapply HΦ
    ipureintro
    intro m hm
    obtain rfl := eq_of_val_eq hm
    rw [factorial, Int.natCast_mul]

/-- The knot of the functional, at `5`. -/
def main : Exp := hl(v(&landinsKnot) v(&factF) #5)

/-- The knot computes the factorial. -/
theorem main_wp : ⊢ WP main {{ v, ⌜v = hl_val(#120)⌝ }} := by
  unfold main
  wp_apply landinsKnot_spec natPre factPost factF factF_spec hl_val(#5) $$ [] with %u %hu
  · ipureintro
    exact ⟨5, rfl⟩
  ipureintro
  exact hu 5 rfl

/-- From every state, the knot is safe and returns `120`. -/
theorem main_adequate (σ : State) : Adequate main σ (fun v => v = hl_val(#120)) :=
  Sig.wp_adequacy (main_wp (S := heapSig)) σ

/-! ## Termination -/

/-- The measure of the factorial: the natural number of the argument. -/
def natOf : Val → Nat
  | .lit (.int n) => n.toNat
  | _ => 0

/-- The functional computes the factorial at a natural number from a function that computes it at
the smaller numbers, and terminates. -/
theorem factF_total_spec {G : S.Know} (f v : Val) :
    [{ (□ ∀ v' (Ψ : Val → S.iProp), ⌜natOf v' < natOf v⌝ -∗ ⌜∃ n : Nat, v' = hl_val(#(n : Int))⌝ -∗
          (∀ u, ⌜∀ n : Nat, v' = hl_val(#(n : Int)) → u = hl_val(#(factorial n : Int))⌝ -∗ Ψ u) -∗
          WP hl(v(&f) v(&v')) @ G ; ⊤ [{ Ψ }]) ∗
        ⌜∃ n : Nat, v = hl_val(#(n : Int))⌝ }]
      hl(v(&factF) v(&f) v(&v)) @ G ; ⊤
    [{ u, RET u; ⌜∀ n : Nat, v = hl_val(#(n : Int)) → u = hl_val(#(factorial n : Int))⌝ }] := by
  wp_start
  iintro %Φ ⟨#Hf, %hv⟩ HΦ
  obtain ⟨n, rfl⟩ := hv
  unfold factF
  wp_rec
  cases n with
  | zero =>
    wp_pures
    iapply HΦ
    ipureintro
    intro m hm
    obtain rfl := eq_of_val_eq hm
    rfl
  | succ k =>
    have htest : decide (((k + 1 : Nat) : Int) = 0) = false := decide_eq_false (by omega)
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    wp_pures
    isimp only [htest]
    wp_pures
    isimp only [hdec]
    wp_apply Hf with %u %hu
    · ipureintro
      show (k : Int).toNat < ((k + 1 : Nat) : Int).toNat
      omega
    · ipureintro
      exact ⟨k, rfl⟩
    obtain rfl := hu k rfl
    wp_pures
    iapply HΦ
    ipureintro
    intro m hm
    obtain rfl := eq_of_val_eq hm
    rw [factorial, Int.natCast_mul]

/-- The knot computes the factorial and terminates. -/
theorem main_twp : ⊢ WP main [{ v, ⌜v = hl_val(#120)⌝ }] := by
  unfold main
  wp_apply landinsKnot_total_spec natPre factPost natOf factF factF_total_spec hl_val(#5) $$ []
    with %u %hu
  · ipureintro
    exact ⟨5, rfl⟩
  ipureintro
  exact hu 5 rfl

/-- From every state, the knot terminates. -/
theorem main_terminates (σ : State) : Relation.StronglyNormalizing ErasedStep ([main], σ) :=
  Sig.twp_total (main_twp (S := heapSig)) σ

end Examples.LandinsKnot
end NoStepIndex

end
