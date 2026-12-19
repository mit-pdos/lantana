module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.Lib.Token

/-! # Spawn and join

Iris-Lean's `spawn` and `join` (`Iris.HeapLang.Lib.Spawn`) at a signature `S` whose base has
the tokens of `Lib/Token.lean`: `spawn f` runs `f #()` in a thread of its own, which stores its
result in a cell, and returns the cell; `join` waits until the cell holds a result.

The result of the thread is stored in the invariant of the cell until it is joined, so its
postcondition is a family of codes, `Ψ : Val → S.Code`, that the invariant stores, as a lock
stores the code `R`. The body of the invariant, `spawnInv γ l Ψ`, is the code of "the cell `l`
holds no result, or a result `w` with `Ψ w` or the token `γ` of the joiner", and the handle
`joinHandle N l Ψ` is the token with the invariant, in the namespace `N`; it has a code found from
its definition (`joinHandle_hasCode`), so that a code stores it, and a thread is joined by the
owner of a resource in which it is sent.

The specifications are Iris-Lean's, as triples at the knowledge `G` at which they take the
meaning `P` of `Ψ`: the precondition of `spawn_spec` is the thread's weakest precondition at
`G` for the postcondition `P v G`, and the postcondition of `join_spec` is `P v G`. The loop of
`join` is proved by the coinduction of the weakest precondition (`wp_cofix`), in the place of
Löb induction.

Iris-Lean's `SpawnG` has no counterpart (the tokens are a member of the base), nor have
`spawnInv_ne` and `joinHandle_ne`: `Ψ` is a family of codes, not of propositions under a later.
The body of the invariant is an abbreviation, never unfolded, where Iris-Lean's `spawnInv` is a
definition unfolded in each proof, as what a code means is found through an abbreviation
(`lockInv` of `HeapLang/Lib/SpinLock.lean`); the cell holds a value, `l ↦ v`, where Iris-Lean's
points-to holds an option, `l ↦ some v`; and the forked thread is the first goal of `wp_fork`,
where Iris-Lean's `wp_apply wp_fork` has the rest of the program first.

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

/-- The body of the invariant of the cell `l` of the thread whose result has the postcondition
`Ψ`: the cell holds no result yet, or a result `w` with either `Ψ w` or the token `γ` of the
joiner who took it. -/
abbrev spawnInv (γ : GName) (l : Loc) (Ψ : Val → S.Code) : S.Code :=
  code(∃ lv : Val, l ↦ lv ∗
    (⌜lv = hl_val(none())⌝ ∨ ∃ w : Val, ⌜lv = hl_val(some(&w))⌝ ∗ (Ψ w ∨ token γ)))

/-- The handle to join the thread of the cell `l`, whose result has the postcondition `Ψ`. -/
def joinHandle (l : Loc) (Ψ : Val → S.Code) : S.iProp :=
  iprop(∃ γ : GName, token γ ∗ inv N (spawnInv γ l Ψ))

/-- The handle has a code, found from its definition: a code stores it under its name. -/
instance joinHandle_hasCode (l : Loc) (Ψ : Val → S.Code) :
    HasCode S.level (joinHandle N l Ψ) := by
  unfold joinHandle; infer_instance

end Predicates

section Specs

variable {S : Sig} [Component (GenMap TokenR) S.Base] (N : Namespace) {G : S.Know}

/-- Spawning `f` with the weakest precondition of `f #()` for the postcondition the meaning of
`Ψ` gives the handle to join it. -/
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

/-- Joining with the handle gives the result of the thread, with the meaning of its
postcondition. -/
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
