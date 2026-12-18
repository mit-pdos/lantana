module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # A closed program with a forked thread, at every signature

The cell of `par` is shared with a forked thread through one invariant over a points-to, written
as in Iris: `inv parN (parBody l)`, a proposition where the invariant takes a code (`↑(parBody l)`
in the argument of a rule). The proof is
at a variable signature `S`, with no other binder (`par_wp`), stated and proved in Iris-Lean's
notation and tactics: `WP par {{ v, … }}`, `wp_alloc`, `iinv`, `wp_store`, `wp_load`. Opening
the invariant gives the proposition, `parBody l`; its namespace is taken from the full mask by
`solve_ndisj`. It is adequate from every state at every signature (`par_adequate`), and at the
standard one (`par_adequate_heapSig`). A triple with the precondition `emp` and a pure
postcondition is adequate (`allocLoad_spec`, `allocLoad_adequate`).

## Main statements
`par_wp`, `par_adequate`, `allocLoad_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Par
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

/-- At every signature, `par` returns `0` or `1`: each thread opens the invariant of the cell
around its access. -/
theorem par_wp : ⊢ WP par {{ v, ⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝ }} := by
  unfold par
  wp_alloc l with Hl
  wp_pures
  imod Sig.inv_alloc parN ↑(parBody l) $$ [Hl] with #Hinv
  · iexists 0
    iframe Hl
    ipureintro; exact Or.inl rfl
  wp_fork
  · -- The forked thread, at the full mask: open, store `1`, close.
    iinv Hinv with ⟨%n, Hl, %_⟩ Hclose
    wp_store
    imod Hclose $$ [Hl]
    · iexists 1
      iframe Hl
      ipureintro; exact Or.inr rfl
    imodintro
    itrivial
  · -- The main thread: open, load, close with the value read.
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

/-- The invariant of the cell allocated open: the namespace is taken from the mask until the
body closes it. -/
example (l : Loc) : l ↦# (0 : Int) ⊢ |={⊤}=> inv parN (parBody l) := by
  iintro Hl
  imod Sig.inv_alloc_open parN ↑(parBody l) with ⟨#Hinv, Hclose⟩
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

/-! ## A triple, adequate -/

/-- Allocate a cell holding `1` and load it, as a triple: at every knowledge, call specification
and hypotheses of coinduction. -/
theorem allocLoad_spec : {{ emp }} hl(let x := ref(#1); !x) {{ v, RET v; ⌜v = hl_val(#1)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  wp_alloc l with Hl
  wp_pures
  wp_load
  iapply HΦ
  ipureintro; rfl

/-- A triple at the full mask with the precondition `emp` and a pure postcondition is adequate:
at the standard signature, the program is safe from every state and returns `1`. -/
theorem allocLoad_adequate (σ : State) :
    Adequate hl(let x := ref(#1); !x) σ (fun v => v = hl_val(#1)) :=
  Sig.triple_adequacy (allocLoad_spec (S := heapSig)) σ

end Examples.Interface.Par
end NoStepIndex

end
