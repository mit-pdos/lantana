module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Sig.Invariants
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Tactics

/-! # Even and odd through two cells

Two functions that call each other through two cells: `even lo` calls at `n - 1` what the cell
`lo` holds, `odd le` what `le` holds. Iris proves them by one Löb induction on their conjunction;
here the claims of both at every integer are introduced together, by the β-step of each, at a
knowledge that holds all of them (`parity_known`, by `Sig.known_cofix_map_pure_step`), and their
total claims of the measure `n` by induction on `n` (`parity_total_known`). The program that calls
`even lo` at `10` returns `true` (`parity_adequate`) and terminates (`parity_terminates`). -/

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
`n - 1`. An abbreviation, so that it is the closure that the program stores in the first cell. -/
abbrev even (lo : Loc) : Val := hl_val(λ n, if n = #0 then #true else (!#lo) (n - #1))

/-- Whether `n` is odd: `false` at `0`, else what the function in the cell `le` returns at
`n - 1`. An abbreviation, so that it is the closure that the program stores in the second cell. -/
abbrev odd (le : Loc) : Val := hl_val(λ n, if n = #0 then #false else (!#le) (n - #1))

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
  | .inl n => hl(&(even lo) #n)
  | .inr n => hl(&(odd le) #n)

/-- The answer of the family: whether `n` is even at `.inl n`, odd at `.inr n`. -/
abbrev parityAnswer : Int ⊕ Int → Bool
  | .inl n => decide (n % 2 = 0)
  | .inr n => decide (n % 2 = 1)

/-- The reduct of the call of the family. -/
abbrev parityBody (le lo : Loc) : Int ⊕ Int → Exp
  | .inl n => hl(if #n = #0 then #true else (!#lo) (#n - #1))
  | .inr n => hl(if #n = #0 then #false else (!#le) (#n - #1))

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
        imod Hclose $$ [$Hle $Hlo]
        imodintro
        ihave Hc := hself (.inr (n - 1)) $$ Hinv
        wp_apply Sig.known_wp $$ Hc with %v %hv
        ipureintro
        rw [hv]
        congr 2
        grind
    · by_cases hn : n = 0
      · subst hn
        wp_pures
        ipureintro
        rfl
      · wp_pures
        wp_bind (!_)
        iinv Hinv with ⟨Hle, Hlo⟩ Hclose
        wp_load
        imod Hclose $$ [$Hle $Hlo]
        imodintro
        ihave Hc := hself (.inl (n - 1)) $$ Hinv
        wp_apply Sig.known_wp $$ Hc with %v %hv
        ipureintro
        rw [hv]
        congr 2
        grind
  · rintro (n | n) <;> pure_step

theorem even_known (le lo : Loc) (n : Int) :
    inv parityN (cells (S := S) le lo) ⊢
      known(WP hl(&(even lo) #n) {{ v, ⌜v = hl_val(#(decide (n % 2 = 0)))⌝ }}) :=
  parity_known le lo (.inl n)

theorem odd_known (le lo : Loc) (n : Int) :
    inv parityN (cells (S := S) le lo) ⊢
      known(WP hl(&(odd le) #n) {{ v, ⌜v = hl_val(#(decide (n % 2 = 1)))⌝ }}) :=
  parity_known le lo (.inr n)

theorem parity_spec {G : S.Know} [S.Generated G] :
    {{ emp }} parity @ G ; ⊤ {{ v, RET v; ⌜v = hl_val(#true)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold parity
  wp_alloc le with Hle
  wp_alloc lo with Hlo
  wp_store
  wp_store
  wp_pures
  imod Sig.inv_alloc parityN (cells le lo) $$ [$Hle $Hlo] with #Hinv
  wp_bind (!_)
  iinv Hinv with ⟨Hle, Hlo⟩ Hclose
  wp_load
  imod Hclose $$ [$Hle $Hlo]
  imodintro
  ihave Hc := even_known le lo 10 $$ Hinv
  wp_apply Sig.known_wp $$ Hc with %v %hv
  iapply HΦ
  ipureintro
  exact hv

theorem parity_adequate (σ : State) : Adequate parity σ (fun v => v = hl_val(#true)) :=
  Sig.triple_adequacy (parity_spec (S := heapSig)) σ

/-! ## Termination -/

theorem parity_total_known (le lo : Loc) (n : Nat) :
    (inv parityN (cells (S := S) le lo) ⊢
      known(WP hl(&(even lo) #(n : Int)) [{ v, ⌜v = hl_val(#(decide ((n : Int) % 2 = 0)))⌝ }]
        at n)) ∧
    (inv parityN (cells (S := S) le lo) ⊢
      known(WP hl(&(odd le) #(n : Int)) [{ v, ⌜v = hl_val(#(decide ((n : Int) % 2 = 1)))⌝ }]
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
      imod Hclose $$ [$Hle $Hlo]
      imodintro
      ihave Hc := ih.2 $$ Hinv
      iapply hrun (by omega) $$ Hc
      iintro %v %hv
      ipureintro
      rw [hv]
      congr 2
      grind
    · refine Sig.known_of_twp fun G _ hrun => ?_
      iintro #Hinv
      wp_rec
      wp_pures
      isimp only [hk]
      wp_bind (!_)
      iinv Hinv with ⟨Hle, Hlo⟩ Hclose
      wp_load
      imod Hclose $$ [$Hle $Hlo]
      imodintro
      ihave Hc := ih.1 $$ Hinv
      iapply hrun (by omega) $$ Hc
      iintro %v %hv
      ipureintro
      rw [hv]
      congr 2
      grind

/-- Stated at what is known, where the total claims run. -/
theorem parity_total_spec :
    [{ emp }] parity @ S.known ; ⊤ [{ v, RET v; ⌜v = hl_val(#true)⌝ }] := by
  wp_start
  iintro %Φ - HΦ
  unfold parity
  wp_alloc le with Hle
  wp_alloc lo with Hlo
  wp_store
  wp_store
  wp_pures
  imod Sig.inv_alloc parityN (cells le lo) $$ [$Hle $Hlo] with #Hinv
  wp_bind (!_)
  iinv Hinv with ⟨Hle, Hlo⟩ Hclose
  wp_load
  imod Hclose $$ [$Hle $Hlo]
  imodintro
  ihave Hc := (parity_total_known le lo 10).1 $$ Hinv
  wp_apply Sig.known_twp $$ Hc with %v %hv
  iapply HΦ
  ipureintro
  exact hv

theorem parity_terminates (σ : State) : Relation.StronglyNormalizing ErasedStep ([parity], σ) :=
  (Sig.total_triple_adequacy (parity_total_spec (S := heapSig)) σ).2

end Examples.EvenOdd
end NoStepIndex

end
