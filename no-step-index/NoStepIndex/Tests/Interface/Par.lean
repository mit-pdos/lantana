module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # A closed program with a forked thread, at every signature

A cell shared with a forked thread through one invariant, `inv parN (parBody l)`, written and
proved in Iris-Lean's notation and tactics at a variable signature (`par_wp`); the invariant may
also be allocated open (`Sig.inv_alloc_open`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Par
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

/-- Allocate a cell holding `0`, fork a thread that stores `1` into it, load it. -/
def par : Exp := hl(let x := ref(#0); fork(x ← #1); !x)

/-- The namespace of the invariant of the cell. -/
abbrev parN : Namespace := nroot.@"par"

variable {S : Sig}

/-- The body of the invariant of the cell `l`: it holds `0` or `1`. -/
abbrev parBody (l : Loc) : S.iProp :=
  iprop(∃ n : Int, l ↦# n ∗ ⌜n = 0 ∨ n = 1⌝)

theorem par_wp : ⊢ WP par {{ v, ⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝ }} := by
  unfold par
  wp_alloc l with Hl
  wp_pures
  imod Sig.inv_alloc parN ↑(parBody l) $$ [Hl] with #Hinv
  · iexists 0
    iframe Hl
    ipureintro; exact Or.inl rfl
  wp_fork
  · -- The forked thread, at the full mask.
    iinv Hinv with ⟨%n, Hl, %_⟩ Hclose
    wp_store
    imod Hclose $$ [Hl]
    · iexists 1
      iframe Hl
      ipureintro; exact Or.inr rfl
    imodintro
    itrivial
  · -- The main thread.
    wp_pures
    iinv Hinv with ⟨%n, Hl, %hn⟩ Hclose
    wp_load
    imod Hclose $$ [Hl]
    · iexists n
      iframe Hl %hn
    imodintro
    ipureintro
    rcases hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The invariant allocated open: its namespace is taken from the mask until the body closes it. -/
example (l : Loc) : l ↦# (0 : Int) ⊢ |={⊤}=> inv parN (parBody l) := by
  iintro Hl
  imod Sig.inv_alloc_open parN ↑(parBody l) with ⟨#Hinv, Hclose⟩
  imod Hclose $$ [Hl]
  · iexists 0
    iframe Hl
    ipureintro; exact Or.inl rfl
  imodintro
  iexact Hinv

end Tests.Interface.Par
end NoStepIndex

end
