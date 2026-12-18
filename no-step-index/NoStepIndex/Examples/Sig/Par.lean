module

public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Tactics

/-! # A closed program with a forked thread, at every signature

The cell of `par` is shared with a forked thread through one invariant over a points-to: the
Iris invariant, `S.inv parN ↑(parBody l)`, of a proposition, which is a code. The proof is at a
variable signature `S`, with no other binder (`par_wp`): the invariant, the bound that contains
its rank, the calls and the masks are found or closed with no hypothesis; opening the invariant
gives the proposition, `parBody l`, and its namespace is taken from the full mask by
`solve_ndisj`. It is adequate from every state at every signature (`par_adequate`), and at the
standard one (`par_adequate_heapSig`).

## Main statements
`par_wp`, `par_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Sig.Par
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

/-- Allocate a cell holding `0`, fork a thread that stores `1` into it, load it. -/
def par : Exp := hl(let x := ref(#0); fork(x ← #1); !x)

/-- The namespace of the invariant of the cell. -/
abbrev parN : Namespace := nroot.@"par"

variable {S : Sig}

/-- The body of the invariant of the cell `l`: it holds `0` or `1`. -/
abbrev parBody (l : Loc) : S.iProp :=
  iprop(∃ n : Int, l ↦# n ∗ ⌜n = 0 ∨ n = 1⌝)

/-- At every signature, `par` returns `0` or `1`: each thread opens the invariant of the cell
around its access. -/
theorem par_wp : ⊢ S.wp ⊤ par (fun v => iprop(⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝)) := by
  unfold par
  wp_bind
  iapply gwp_alloc
  iintro %l Hl
  wp_pures
  imod Sig.inv_alloc parN ↑(parBody (S := S) l) $$ [Hl] with #Hinv
  · iexists 0
    iframe Hl
    ipureintro; exact Or.inl rfl
  wp_bind
  iapply gwp_fork
  · -- The forked thread, at the full mask: open, store `1`, close.
    imod Sig.inv_acc $$ Hinv with ⟨⟨%n, Hl, %_⟩, Hclose⟩
    iapply gwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iexists 1
      iframe Hl
      ipureintro; exact Or.inr rfl
    imodintro
    itrivial
  · -- The main thread: open, load, close with the value read.
    wp_pures
    imod Sig.inv_acc $$ Hinv with ⟨⟨%n, Hl, %hn⟩, Hclose⟩
    iapply gwp_load $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iexists n
      iframe Hl %hn
    imodintro
    ipureintro
    rcases hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The invariant of the cell allocated open: the namespace is taken from the mask until the
body closes it. -/
example (l : Loc) : l ↦# (0 : Int) ⊢ S.fupd ⊤ ⊤ (S.inv parN ↑(parBody (S := S) l)) := by
  iintro Hl
  imod Sig.inv_alloc_open parN ↑(parBody (S := S) l) with ⟨#Hinv, Hclose⟩
  imod Hclose $$ [Hl]
  · iexists 0
    iframe Hl
    ipureintro; exact Or.inl rfl
  imodintro
  iexact Hinv

/-- At every signature, `par` is safe from every state and returns `0` or `1`. -/
theorem par_adequate (S : Sig) (σ : State) :
    Adequate par σ (fun v => v = hl_val(#0) ∨ v = hl_val(#1)) :=
  Sig.wp_adequacy (par_wp (S := S)) σ

/-- At the standard signature. -/
theorem par_adequate_heapSig (σ : State) :
    Adequate par σ (fun v => v = hl_val(#0) ∨ v = hl_val(#1)) :=
  par_adequate heapSig σ

end Examples.Sig.Par
end NoStepIndex

end
