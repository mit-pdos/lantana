module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Sig.Invariants
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Tactics

/-! # Even and odd through two cells

`even lo n` returns whether `n` is even and `odd le n` whether it is odd: each answers at `0`,
else calls at `n - 1` the function that the other cell holds. A program stores `even lo` in the
cell `le` and `odd le` in the cell `lo`, under an invariant of the two cells (`cells`), and calls
what `le` holds at `10`: it returns `true`, at every generated knowledge (`parity_spec`,
`parity_adequate`), and terminates, at what is known, where the total claims run (`parity_twp`,
`parity_terminates`).

Iris proves the specifications of the two functions by one Löb induction on their conjunction,
both under a later, the β-step of each stripping it before the call of the other. Here the claims
of both at every integer are introduced together, by the β-step of each, at a knowledge `G` that
holds all of them (`parity_known`, by `Sig.known_cofix_map_pure_step`, the rule of a family of
claims); the total claims of the measure `n` are introduced
together by induction on `n`, each from the claim of the other at `n - 1`, of a smaller measure
(`parity_total_known`, by `Sig.known_of_twp`).

## Main statements
`even_known`, `odd_known`, `parity_adequate`, `parity_total_known`, `parity_terminates` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.EvenOdd
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

variable {S : Sig}

/-! ## The program -/

/-- Whether `n` is even: `true` at `0`, else what the function in the cell `lo` returns at
`n - 1`. -/
def even (lo : Loc) : Val := hl_val(λ n, if n = #0 then #true else (!#lo) (n - #1))

/-- Whether `n` is odd: `false` at `0`, else what the function in the cell `le` returns at
`n - 1`. -/
def odd (le : Loc) : Val := hl_val(λ n, if n = #0 then #false else (!#le) (n - #1))

/-- Allocate two cells, store `even` in the first and `odd` in the second, each reading the other
cell, and call what the first holds at `10`. -/
def parity : Exp := hl(
  let le := ref(#());
  let lo := ref(#());
  le ← (λ n, if n = #0 then #true else (!lo) (n - #1));
  lo ← (λ n, if n = #0 then #false else (!le) (n - #1));
  (!le) #10)

/-- The namespace of the invariant of the two cells. -/
abbrev parityN : Namespace := nroot.@"parity"

/-- The cell `le` holds `even lo` and the cell `lo` holds `odd le`. -/
abbrev cells (le lo : Loc) : S.Code := code(le ↦ even lo ∗ lo ↦ odd le)

/-! ## Partial correctness -/

/-- The call of the family at `.inl n`, `even lo` at `n`, and at `.inr n`, `odd le` at `n`. -/
abbrev parityCall (le lo : Loc) : Int ⊕ Int → Exp
  | .inl n => hl(v(&(even lo)) #n)
  | .inr n => hl(v(&(odd le)) #n)

/-- The answer of the family: whether `n` is even at `.inl n`, odd at `.inr n`. -/
abbrev parityAnswer : Int ⊕ Int → Bool
  | .inl n => decide (n % 2 = 0)
  | .inr n => decide (n % 2 = 1)

/-- The reduct of the call of the family. -/
abbrev parityBody (le lo : Loc) : Int ⊕ Int → Exp
  | .inl n => hl(if #n = #0 then #true else (!#lo) (#n - #1))
  | .inr n => hl(if #n = #0 then #false else (!#le) (#n - #1))

/-- The claims of `even lo` and of `odd le` at every integer are known together, from the
invariant of the cells. -/
theorem parity_known (le lo : Loc) :
    ∀ i : Int ⊕ Int, inv parityN (cells (S := S) le lo) ⊢
      known(WP (parityCall le lo i) {{ v, ⌜v = hl_val(#(parityAnswer i))⌝ }}) := by
  refine Sig.known_cofix_map_pure_step (e' := parityBody le lo) (fun G _ hself i => ?_) ?_
  · iintro #Hinv
    rcases i with n | n
    · by_cases hn : n = 0
      · subst hn
        wp_pures
        ipureintro
        rfl
      · wp_pures
        wp_bind (!_)
        iinv Hinv with ⟨Hle, Hlo⟩ Hclose
        wp_load
        imod Hclose $$ [Hle Hlo]
        · iframe
        imodintro
        ihave Hc := hself (.inr (n - 1)) $$ Hinv
        wp_apply Sig.known_wp $$ Hc with %v %hv
        ipureintro
        have h : parityAnswer (.inr (n - 1)) = parityAnswer (.inl n) := by
          simp only [parityAnswer, decide_eq_decide]
          omega
        rw [hv, h]
    · by_cases hn : n = 0
      · subst hn
        wp_pures
        ipureintro
        rfl
      · wp_pures
        wp_bind (!_)
        iinv Hinv with ⟨Hle, Hlo⟩ Hclose
        wp_load
        imod Hclose $$ [Hle Hlo]
        · iframe
        imodintro
        ihave Hc := hself (.inl (n - 1)) $$ Hinv
        wp_apply Sig.known_wp $$ Hc with %v %hv
        ipureintro
        have h : parityAnswer (.inl (n - 1)) = parityAnswer (.inr n) := by
          simp only [parityAnswer, decide_eq_decide]
          omega
        rw [hv, h]
  · rintro (n | n) <;> pure_step

/-- The claims of `even lo` are known at every integer, from the invariant of the cells. -/
theorem even_known (le lo : Loc) (n : Int) :
    inv parityN (cells (S := S) le lo) ⊢
      known(WP hl(v(&(even lo)) #n) {{ v, ⌜v = hl_val(#(decide (n % 2 = 0)))⌝ }}) :=
  parity_known le lo (.inl n)

/-- The claims of `odd le` are known at every integer, from the invariant of the cells. -/
theorem odd_known (le lo : Loc) (n : Int) :
    inv parityN (cells (S := S) le lo) ⊢
      known(WP hl(v(&(odd le)) #n) {{ v, ⌜v = hl_val(#(decide (n % 2 = 1)))⌝ }}) :=
  parity_known le lo (.inr n)

/-- The program returns `true`, at every generated knowledge: the function it calls is the one
the first cell holds, whose claim at `10` is known. -/
theorem parity_spec {G : S.Know} [S.Generated G] :
    {{ emp }} parity @ G ; ⊤ {{ v, RET v; ⌜v = hl_val(#true)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold parity
  wp_alloc le with Hle
  wp_pures
  wp_alloc lo with Hlo
  wp_pures
  wp_store
  wp_pures
  wp_store
  wp_pures
  imod Sig.inv_alloc parityN (cells le lo) $$ [Hle Hlo] with #Hinv
  · unfold even odd
    iframe
  wp_bind (!_)
  iinv Hinv with ⟨Hle, Hlo⟩ Hclose
  wp_load
  imod Hclose $$ [Hle Hlo]
  · iframe
  imodintro
  ihave Hc := even_known le lo 10 $$ Hinv
  ihave Hc := Sig.known_le (G := G) _ $$ Hc
  wp_apply Sig.known_wp $$ Hc with %v %hv
  iapply HΦ
  ipureintro
  exact hv

/-- From every state, the program returns `true`. -/
theorem parity_adequate (σ : State) : Adequate parity σ (fun v => v = hl_val(#true)) :=
  Sig.triple_adequacy (parity_spec (S := heapSig)) σ

/-! ## Termination -/

/-- The total claims of `even lo` and of `odd le` at every natural number `n`, of the measure `n`,
are known together, from the invariant of the cells, by induction on `n`: each calls the other at
`n - 1`, a claim of a smaller measure. -/
theorem parity_total_known (le lo : Loc) (n : Nat) :
    (inv parityN (cells (S := S) le lo) ⊢
      known(WP hl(v(&(even lo)) #(n : Int)) [{ v, ⌜v = hl_val(#(decide ((n : Int) % 2 = 0)))⌝ }]
        at n)) ∧
    (inv parityN (cells (S := S) le lo) ⊢
      known(WP hl(v(&(odd le)) #(n : Int)) [{ v, ⌜v = hl_val(#(decide ((n : Int) % 2 = 1)))⌝ }]
        at n)) := by
  induction n with
  | zero =>
    constructor
    all_goals
      refine Sig.known_of_twp fun G _ _ => ?_
      iintro #Hinv
      wp_rec
      wp_pures
      ipureintro
      rfl
  | succ k ih =>
    have hk : ((k + 1 : Nat) : Int) - 1 = k := by omega
    constructor
    · refine Sig.known_of_twp fun G _ hrun => ?_
      iintro #Hinv
      wp_rec
      wp_pures
      isimp only [hk]
      wp_bind (!_)
      iinv Hinv with ⟨Hle, Hlo⟩ Hclose
      wp_load
      imod Hclose $$ [Hle Hlo]
      · iframe
      imodintro
      ihave Hc := ih.2 $$ Hinv
      ihave Hc := Sig.known_le (G := G) _ $$ Hc
      iapply hrun (by omega) $$ Hc
      iintro %v %hv
      ipureintro
      rw [hv, show decide ((k : Int) % 2 = 1) = decide (((k + 1 : Nat) : Int) % 2 = 0) by
        simp only [decide_eq_decide]
        omega]
    · refine Sig.known_of_twp fun G _ hrun => ?_
      iintro #Hinv
      wp_rec
      wp_pures
      isimp only [hk]
      wp_bind (!_)
      iinv Hinv with ⟨Hle, Hlo⟩ Hclose
      wp_load
      imod Hclose $$ [Hle Hlo]
      · iframe
      imodintro
      ihave Hc := ih.1 $$ Hinv
      ihave Hc := Sig.known_le (G := G) _ $$ Hc
      iapply hrun (by omega) $$ Hc
      iintro %v %hv
      ipureintro
      rw [hv, show decide ((k : Int) % 2 = 0) = decide (((k + 1 : Nat) : Int) % 2 = 1) by
        simp only [decide_eq_decide]
        omega]

/-- The program returns `true` and terminates: the claim of the function the first cell holds, of
the measure `10`, is known. -/
theorem parity_twp : ⊢ WP parity [{ v, ⌜v = hl_val(#true)⌝ }] := by
  unfold parity
  wp_alloc le with Hle
  wp_pures
  wp_alloc lo with Hlo
  wp_pures
  wp_store
  wp_pures
  wp_store
  wp_pures
  imod Sig.inv_alloc parityN (cells le lo) $$ [Hle Hlo] with #Hinv
  · unfold even odd
    iframe
  wp_bind (!_)
  iinv Hinv with ⟨Hle, Hlo⟩ Hclose
  wp_load
  imod Hclose $$ [Hle Hlo]
  · iframe
  imodintro
  ihave Hc := (parity_total_known le lo 10).1 $$ Hinv
  wp_apply Sig.known_twp $$ Hc with %v %hv
  ipureintro
  exact hv

/-- From every state, the program terminates. -/
theorem parity_terminates (σ : State) : Relation.StronglyNormalizing ErasedStep ([parity], σ) :=
  Sig.twp_total (parity_twp (S := heapSig)) σ

end Examples.EvenOdd
end NoStepIndex

end
