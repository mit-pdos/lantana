module

public import NoStepIndex.HeapLang.Lib.LandinsKnot
public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Sig.Standard

/-! # The factorial by Landin's knot

Landin's knot (`HeapLang/Lib/LandinsKnot.lean`) ties the functional of the factorial, `factF`,
whose recursive call is the function it is given; `main` is the knot at `5`. The partial
specification of the functional needs no induction on the number (`factF_spec`); the total one
takes the total triple of the function at the smaller numbers (`factF_total_spec`). The knot
returns `120` from every state (`main_adequate`) and terminates (`main_terminates`). -/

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

theorem factF_spec {G : S.Know} (f v : Val) :
    {{ (□ ∀ (v' : Val), known[G]({{ natPre v' }} hl(&f &v') {{ u, factPost u v' }})) ∗
        ⌜∃ n : Nat, v = hl_val(#(n : Int))⌝ }}
      hl(&factF &f &v) @ G ; ⊤
    {{ u, RET u; ⌜∀ n : Nat, v = hl_val(#(n : Int)) → u = hl_val(#(factorial n : Int))⌝ }} := by
  wp_start
  iintro %Φ ⟨#Hf, %hv⟩ HΦ
  obtain ⟨n, rfl⟩ := hv
  wp_rec
  cases n with
  | zero =>
    wp_pures
    iapply HΦ
    ipureintro
    intro m hm
    obtain rfl : 0 = m := by grind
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
    obtain rfl : k + 1 = m := by grind
    rw [factorial, Int.natCast_mul]

/-- The knot of the functional, at `5`. -/
def main : Exp := hl(&landinsKnot &factF #5)

theorem main_spec {G : S.Know} [S.Generated G] :
    {{ emp }} main @ G ; ⊤ {{ v, RET v; ⌜v = hl_val(#120)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold main
  wp_apply landinsKnot_spec (hF := factF_spec) $$ [] with %u %hu
  · ipureintro
    exact ⟨5, rfl⟩
  iapply HΦ
  ipureintro
  exact hu 5 rfl

theorem main_adequate (σ : State) : Adequate main σ (fun v => v = hl_val(#120)) :=
  Sig.triple_adequacy (main_spec (S := heapSig)) σ

/-! ## Termination -/

/-- The measure of the factorial: the natural number of the argument. -/
def natOf : Val → Nat
  | .lit (.int n) => n.toNat
  | _ => 0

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
  wp_rec
  cases n with
  | zero =>
    wp_pures
    iapply HΦ
    ipureintro
    intro m hm
    obtain rfl : 0 = m := by grind
    rfl
  | succ k =>
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    wp_pures
    isimp only [hdec]
    wp_apply Hf with %u %hu
    · ipureintro
      exact ⟨by simp [natOf], k, rfl⟩
    obtain rfl := hu k rfl
    wp_pures
    iapply HΦ
    ipureintro
    intro m hm
    obtain rfl : k + 1 = m := by grind
    rw [factorial, Int.natCast_mul]

/-- Stated at what is known, where the total claims run. -/
theorem main_total_spec : [{ emp }] main @ S.known ; ⊤ [{ v, RET v; ⌜v = hl_val(#120)⌝ }] := by
  wp_start
  iintro %Φ - HΦ
  unfold main
  wp_apply landinsKnot_total_spec natPre factPost (hF := factF_total_spec) $$ [] with %u %hu
  · ipureintro
    exact ⟨5, rfl⟩
  iapply HΦ
  ipureintro
  exact hu 5 rfl

theorem main_terminates (σ : State) : Relation.StronglyNormalizing ErasedStep ([main], σ) :=
  (Sig.total_triple_adequacy (main_total_spec (S := heapSig)) σ).2

end Examples.LandinsKnot
end NoStepIndex

end
