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
  number; so the knot returns `120`, at every generated knowledge (`main_spec`), from every
  state (`main_adequate`, at `heapSig`).
- Total correctness: the functional gives the factorial at a natural number, and terminates, from
  the total triple of a function that does so at the smaller numbers, in its precondition
  (`factF_total_spec`), the measure being the number (`natOf`); so the knot returns `120` and
  terminates (`main_total_spec`, at what is known, where the total claims run), from every state
  (`main_terminates`).

## Main statements
`main_spec`, `main_adequate`, `main_total_spec`, `main_terminates` -/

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

/-- The functional computes the factorial at a natural number from a function of which the
knowledge `G` holds the claims at every argument. -/
theorem factF_spec {G : S.Know} (f v : Val) :
    {{ (□ ∀ (v' : Val), known[G]({{ natPre v' }} hl(&f &v') {{ u, factPost u v' }})) ∗
        ⌜∃ n : Nat, v = hl_val(#(n : Int))⌝ }}
      hl(&factF &f &v) @ G ; ⊤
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
    obtain rfl : 0 = m := by simp at hm; omega
    rfl
  | succ k =>
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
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
    obtain rfl : k + 1 = m := by simp at hm; omega
    rw [factorial, Int.natCast_mul]

/-- The knot of the functional, at `5`. -/
def main : Exp := hl(&landinsKnot &factF #5)

/-- The knot computes the factorial, at every generated knowledge. -/
theorem main_spec {G : S.Know} [S.Generated G] :
    {{ emp }} main @ G ; ⊤ {{ v, RET v; ⌜v = hl_val(#120)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold main
  wp_apply landinsKnot_spec natPre factPost factF factF_spec hl_val(#5) $$ [] with %u %hu
  · ipureintro
    exact ⟨5, rfl⟩
  iapply HΦ
  ipureintro
  exact hu 5 rfl

/-- From every state, the knot is safe and returns `120`. -/
theorem main_adequate (σ : State) : Adequate main σ (fun v => v = hl_val(#120)) :=
  Sig.triple_adequacy (main_spec (S := heapSig)) σ

/-! ## Termination -/

/-- The measure of the factorial: the natural number of the argument. -/
def natOf : Val → Nat
  | .lit (.int n) => n.toNat
  | _ => 0

/-- The functional computes the factorial at a natural number, and terminates, from the total triple
of a function that does so at the smaller numbers. -/
theorem factF_total_spec {G : S.Know} (f v : Val) :
    [{ (□ ∀ v', [{ ⌜natOf v' < natOf v⌝ ∗ ⌜∃ n : Nat, v' = hl_val(#(n : Int))⌝ }]
          hl(&f &v') @ G ; ⊤
          [{ u, RET u; ⌜∀ n : Nat, v' = hl_val(#(n : Int)) → u = hl_val(#(factorial n : Int))⌝ }]) ∗
        ⌜∃ n : Nat, v = hl_val(#(n : Int))⌝ }]
      hl(&factF &f &v) @ G ; ⊤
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
    obtain rfl : 0 = m := by simp at hm; omega
    rfl
  | succ k =>
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    wp_pures
    isimp only [hdec]
    wp_apply Hf with %u %hu
    · ipureintro
      refine ⟨?_, k, rfl⟩
      change (k : Int).toNat < ((k + 1 : Nat) : Int).toNat
      omega
    obtain rfl := hu k rfl
    wp_pures
    iapply HΦ
    ipureintro
    intro m hm
    obtain rfl : k + 1 = m := by simp at hm; omega
    rw [factorial, Int.natCast_mul]

/-- The knot computes the factorial and terminates, at what is known, where the total claims
run. -/
theorem main_total_spec : [{ emp }] main @ S.known ; ⊤ [{ v, RET v; ⌜v = hl_val(#120)⌝ }] := by
  wp_start
  iintro %Φ - HΦ
  unfold main
  wp_apply landinsKnot_total_spec natPre factPost natOf factF factF_total_spec hl_val(#5) $$ []
    with %u %hu
  · ipureintro
    exact ⟨5, rfl⟩
  iapply HΦ
  ipureintro
  exact hu 5 rfl

/-- From every state, the knot terminates. -/
theorem main_terminates (σ : State) : Relation.StronglyNormalizing ErasedStep ([main], σ) :=
  (Sig.total_triple_adequacy (main_total_spec (S := heapSig)) σ).2

end Examples.LandinsKnot
end NoStepIndex

end
