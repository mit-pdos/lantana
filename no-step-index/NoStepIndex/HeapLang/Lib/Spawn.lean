module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.Lib.Token

/-! # Spawn and join

Iris-Lean's `spawn` and `join` (`Iris.HeapLang.Lib.Spawn`). The result of the thread is stored in
the invariant of its cell, `spawnInv γ l Ψ`, until it is joined, so its postcondition is a family
of codes `Ψ : Val → S.Code`; the handle `joinHandle N l Ψ` has a code, so a thread may be joined by
the owner of a resource in which it is sent. The loop of `join` is proved by `wp_cofix`, where
Iris uses Löb induction.

## Main statements
`spawn_spec`, `join_spec` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.Spawn
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic
open Iris.HeapLang (Loc Val)
open HeapLangNotation
open Formula
open scoped Sig

/-- Run `f` in a thread of its own, whose result it stores in a cell that it returns. -/
def spawn : Val :=
  hl_val(λ f, let c := ref(none()); fork(c ← some(f #())); c)

/-- Wait until the cell `c` holds a result, and return it. -/
def join : Val :=
  hl_val(rec join c := match !c with | some(x) => x | none() => join c)

section Predicates

variable {S : Sig} [Component (GenMap TokenR) S.Base] (N : Namespace)

/-- The body of the invariant of the cell `l`: no result yet, or a result `w` with `Ψ w` or the
token `γ` of the joiner. An abbreviation, so that its meaning is found from that of `Ψ`. -/
abbrev spawnInv (γ : GName) (l : Loc) (Ψ : Val → S.Code) : S.Code :=
  code(∃ lv : Val, l ↦ lv ∗
    (⌜lv = hl_val(none())⌝ ∨ ∃ w : Val, ⌜lv = hl_val(some(&w))⌝ ∗ (Ψ w ∨ token γ)))

/-- The handle to join the thread of the cell `l`, whose result has the postcondition `Ψ`. -/
def joinHandle (l : Loc) (Ψ : Val → S.Code) : S.iProp :=
  iprop(∃ γ : GName, token γ ∗ inv N (spawnInv γ l Ψ))

instance joinHandle_hasCode (l : Loc) (Ψ : Val → S.Code) :
    HasCode S.level (joinHandle N l Ψ) := by
  unfold joinHandle; infer_instance

end Predicates

section Specs

variable {S : Sig} [Component (GenMap TokenR) S.Base] (N : Namespace) {G : S.Know}

theorem spawn_spec (Ψ : Val → S.Code) {P : Val → S.Know → S.iProp} [∀ v, (Ψ v).Means (P v)]
    (f : Val) :
    {{ WP hl(&f #()) @ G ; ⊤ {{ v, P v G }} }} hl(&spawn &f) @ G ; ⊤
    {{ (l : Loc), RET hl_val(#l); joinHandle N l Ψ }} := by
  wp_start
  iintro %Φ Hf HΦ
  wp_rec
  wp_alloc l with Hl
  imod token_alloc with ⟨%γ, Hγ⟩
  imod Sig.inv_alloc N (spawnInv γ l Ψ) $$ [Hl] with #Hinv
  · iexists _
    iframe Hl
    ileft; itrivial
  wp_pures
  wp_fork $$ [Hf]
  · -- The thread: run `f`, and store its result.
    wp_apply Sig.wp_wand $$ Hf with %v Hv
    wp_pures
    iinv Hinv with ⟨%lv, Hl, -⟩
    wp_store
    iintro !> {$Hl}
    iright; iexists v; iframe Hv; itrivial
  · -- The main thread: return the cell, with the handle.
    wp_pures
    iapply HΦ
    unfold joinHandle
    iexists γ
    iframe Hγ Hinv

theorem join_spec (Ψ : Val → S.Code) {P : Val → S.Know → S.iProp} [∀ v, (Ψ v).Means (P v)]
    (l : Loc) :
    {{ joinHandle N l Ψ }} hl(&join #l) @ G ; ⊤ {{ v, RET v; P v G }} := by
  wp_start
  unfold joinHandle
  iintro %Φ ⟨%γ, Hγ, #Hinv⟩ HΦ
  wp_cofix as IH
  wp_rec
  wp_bind (!_)
  iinv Hinv with ⟨%lv, Hl, Hcond⟩
  wp_load
  iintro !> {$Hl}
  icases Hcond with (%Heq | ⟨%w, %Heq, (HΨ | Hγ')⟩) <;> subst Heq
  · isplitr
    · ileft; itrivial
    wp_pures
    iapply IH $$ Hγ HΦ
  · isplitl [Hγ]
    · iright; iframe Hγ; itrivial
    wp_pures
    iapply HΦ $$ HΨ
  · icombine Hγ Hγ' gives %⟨⟩

end Specs

end HeapLang.Spawn
end NoStepIndex

end
