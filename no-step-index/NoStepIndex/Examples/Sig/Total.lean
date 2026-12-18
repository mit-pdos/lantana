module

public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Tactics

/-! # Total proofs at every signature

The total weakest precondition of a signature, `S.twpAt G E e Φ` at a knowledge and `S.twp E e Φ`
at what is known, takes the same rules as the partial one: a countdown loop by induction, at
every knowledge (`countdown_twpAt`), and a program whose cell is in an invariant, opened and
closed around each access in the total weakest precondition (`total_twp`). Termination holds from
every state, at every signature (`total_terminates`).

## Main statements
`countdown_twpAt`, `total_twp`, `total_terminates` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Sig.Total
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

variable {S : Sig}

/-! ## A countdown loop -/

/-- Count the cell `l` down to zero. -/
def countdown : Val :=
  hl_val(rec f l := let n := !l; if n = #0 then #() else (l ← n - #1; f l))

/-- At every signature and knowledge, the countdown from `n` terminates with the cell at `0`, by
induction on `n`. -/
theorem countdown_twpAt {G : S.Know} {E : NSet Name} (n : Nat) (l : Loc) :
    l ↦# (n : Int) ⊢ S.twpAt G E hl(v(&countdown) #l) (fun _ => iprop(l ↦# (0 : Int))) := by
  induction n with
  | zero =>
    iintro Hl
    wp_rec
    wp_bind
    iapply twp_load $$ Hl
    iintro Hl
    wp_pures
    iexact Hl
  | succ k ih =>
    have htest : decide (((k + 1 : Nat) : Int) = 0) = false := decide_eq_false (by omega)
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    iintro Hl
    wp_rec
    wp_bind
    iapply twp_load $$ Hl
    iintro Hl
    wp_pures
    isimp only [htest]
    wp_pures
    isimp only [hdec]
    wp_bind
    iapply twp_store $$ Hl
    iintro Hl
    wp_pures
    iapply ih $$ Hl

/-! ## An invariant in a total proof -/

/-- The namespace of the invariant of the cell. -/
abbrev totalN : Namespace := nroot.@"total"

/-- The body of the invariant: the cell holds a natural number. -/
abbrev totalBody (l : Loc) : S.iProp :=
  iprop(∃ n : Int, l ↦# n ∗ ⌜0 ≤ n⌝)

/-- Allocate a cell holding `0`, store `5`, read it, reset it to `0`, return what it read. -/
def total : Exp :=
  hl(let x := ref(#0); x ← #5; let n := !x; x ← #0; n)

/-- At every signature, the program returns a natural number, with its cell in an invariant
opened around each access. -/
theorem total_twp : ⊢ S.twp ⊤ total (fun v => iprop(∃ n : Int, ⌜v = hl_val(#n) ∧ 0 ≤ n⌝)) := by
  unfold total
  wp_bind
  iapply twp_alloc
  iintro %l Hl
  wp_pures
  imod Sig.inv_alloc totalN ↑(totalBody (S := S) l) $$ [Hl] with #Hinv
  · iexists 0
    iframe Hl
    ipureintro; exact Int.le_refl 0
  wp_bind
  imod Sig.inv_acc $$ Hinv with ⟨⟨%n, Hl, %_⟩, Hclose⟩
  iapply twp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists 5
    iframe Hl
    ipureintro; decide
  imodintro
  wp_pures
  wp_bind
  imod Sig.inv_acc $$ Hinv with ⟨⟨%n, Hl, %hn⟩, Hclose⟩
  iapply twp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists n
    iframe Hl %hn
  imodintro
  wp_pures
  wp_bind
  imod Sig.inv_acc $$ Hinv with ⟨⟨%m, Hl, %_⟩, Hclose⟩
  iapply twp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists 0
    iframe Hl
    ipureintro; exact Int.le_refl 0
  imodintro
  wp_pures
  iexists n
  ipureintro; exact ⟨rfl, hn⟩

/-- At every signature, the program terminates from every state. -/
theorem total_terminates (S : Sig) (σ : State) :
    Relation.StronglyNormalizing ErasedStep ([total], σ) :=
  Sig.twp_total (total_twp (S := S)) σ

end Examples.Sig.Total
end NoStepIndex

end
