module

public import NoStepIndex.HeapLang.HeapLang

/-! # HeapLang programs in the later-free program logic

Worked proofs in the proof mode, generic over the logic, the registry, the domain, the decoder
and the heap interface: no model is needed (`docs/two-foundations.md` §2). A sequential program
under `pwp` and `twp`; a loop that runs for ever, which satisfies every postcondition under the
partial `pwp` by coinduction and has no total `twp` at all; a countdown by induction; a cell
shared with a forked thread, which runs at the full mask, through an invariant; and an invariant
whose label names its own cell (`inv_alloc_dep`), which stores an update that runs while the
invariant is open. Over a registry the invariant rules ask that the cells that can hold the label
are cells of the domain, and that the namespace is in the mask; the tower gives them under a
bound, where the first is found by instance search (`Model/InvTower/Invariants.lean`). -/

@[expose] public section

namespace NoStepIndex
namespace Basics.HeapLangBasic
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Ce Nm K : Type _}
  [Registry PROP Ce Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Ce} {d : K → PROP} {E : NSet Nm}

/-! ## 1. A sequential program -/

/-- Allocate a cell, store into it, load it back. -/
def seq : Exp := hl(let x := ref(#0); x ← #42; !x)

theorem seq_pwp : ⊢ pwp S d ∅ ⊥ E seq (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
  unfold seq
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  hl_bind
  iapply gwp_store $$ Hl
  iintro Hl
  hl_pures
  iapply gwp_load $$ Hl
  iintro Hl
  ipureintro
  rfl

theorem seq_twp : ⊢ twp S d E seq (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
  unfold seq
  hl_bind
  iapply twp_alloc
  iintro %l Hl
  hl_pures
  hl_bind
  iapply twp_store $$ Hl
  iintro Hl
  hl_pures
  iapply twp_load $$ Hl
  iintro Hl
  ipureintro
  rfl

/-! ## 2. A loop that runs forever -/

/-- The function that calls itself forever. -/
def loop : Val := hl_val(rec f x := f x)

/-- The diverging program: it steps to itself. -/
def loopProg : Exp := hl(v(&loop) #())

theorem loopProg_step : loopProg -ᵖ-> loopProg :=
  purePrimStep_beta

theorem loop_pwp {Φ : Val → PROP} : ⊢ pwp S d ∅ ⊥ E loopProg Φ :=
  gwp_of_pure_step_self loopProg_step

/-- Under the total `twp` the diverging program yields `False` inside a masked update (with world
satisfaction, which adequacy provides, `False` itself), by induction (`twp_ind`). -/
theorem loop_twp_false {Φ : Val → PROP} :
    twp S d E loopProg Φ ⊢ ∀ σ, stateInterp σ -∗ fupd S d E E iprop(False) := by
  refine Entails.trans (twp_ind (X := fun a => iprop(∀ σ, stateInterp σ -∗
    fupd S d a.1 a.1 iprop(⌜a.2.1 ≠ loopProg⌝))) ?_) ?_
  · rintro ⟨E, e, Φ⟩
    by_cases he : e = loopProg
    · subst he
      iintro H %σ HSI
      imod wpPre_pure_step_elim loopProg_step $$ H HSI with ⟨HSI, H⟩
      iapply H $$ HSI
    · iintro - %σ -
      imodintro
      ipureintro
      exact he
  · iintro H %σ HSI
    imod H $$ HSI with %h
    exact absurd rfl h

/-! ## 3. A countdown loop, by induction -/

/-- Count the cell `l` down to zero. -/
def countdown : Val :=
  hl_val(rec f l := let n := !l; if n = #0 then #() else (l ← n - #1; f l))

theorem countdown_twp (n : Nat) (l : Loc) :
    l ↦# (n : Int) ⊢ twp S d E hl(v(&countdown) #l) (fun _ => iprop(l ↦# (0 : Int))) := by
  induction n with
  | zero =>
    iintro Hl
    hl_rec
    hl_bind
    iapply twp_load $$ Hl
    iintro Hl
    hl_pures
    hl_value
    iexact Hl
  | succ k ih =>
    iintro Hl
    hl_rec
    hl_bind
    iapply twp_load $$ Hl
    iintro Hl
    hl_pures
    hl_bind
    iapply twp_store $$ Hl
    iintro Hl
    hl_pures
    iapply ih $$ Hl

/-! ## 4. A cell shared with a forked thread, through an invariant

Each thread opens the invariant of the cell around its atomic access; the forked thread runs at
the full mask `NSet.univ`, which contains every namespace. -/

/-- Allocate a cell holding `0`, fork a thread that stores `1` into it, load it. -/
def par : Exp := hl(let x := ref(#0); fork(x ← #1); !x)

theorem par_pwp {N : NSet Nm} {c : Loc → K} (hS : ∀ l k, admits (PROP := PROP) k (c l) → k ∈ S)
    (hNE : N ⊆ E) (hc : ∀ l, d (c l) ⊣⊢ iprop(∃ n : Int, l ↦# n ∗ ⌜n = 0 ∨ n = 1⌝))
    (hfresh : ∀ l, PredInfinite fun k =>
      k ∈ S ∧ name (PROP := PROP) k ∈ N ∧ admits (PROP := PROP) k (c l)) :
    ⊢ pwp S d ∅ ⊥ E par (fun v => iprop(⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝)) := by
  unfold par
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod inv_alloc (hfresh l) $$ [Hl] with #Hinv
  · iapply (hc l).2
    iexists 0
    iframe Hl
    ipureintro; exact Or.inl rfl
  hl_bind
  iapply gwp_fork
  · -- The forked thread, at the full mask: open, store `1`, close.
    imod inv_acc (hS l) (NSet.subset_univ N) $$ Hinv with ⟨Hd, Hclose⟩
    icases (hc l).1 $$ Hd with ⟨%n, Hl, %_⟩
    iapply gwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iapply (hc l).2
      iexists 1
      iframe Hl
      ipureintro; exact Or.inr rfl
    imodintro
    itrivial
  · -- The main thread: open, load, close with the value read.
    hl_pures
    imod inv_acc (hS l) hNE $$ Hinv with ⟨Hd, Hclose⟩
    icases (hc l).1 $$ Hd with ⟨%n, Hl, %hn⟩
    iapply gwp_load $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iapply (hc l).2
      iexists n
      iframe Hl %hn
    imodintro
    ipureintro
    rcases hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ## 5. An invariant whose label names its own cell

The label of the fresh cell `k` reads as an update stored at the mask `E ∖ {name k}`: it may open
every invariant of `E` but those of the name of `k`, its own among them (`inv_alloc_dep`,
`tag_acc`). -/

omit [HeapG PROP Loc (Option Val)] in
theorem stored_update_run {N : NSet Nm} {c : Ce → K} {P Q : PROP}
    (hS : ∀ k, admits (PROP := PROP) k (c k) → k ∈ S) (hNE : N ⊆ E)
    (hc : ∀ k, d (c k) ⊣⊢
      iprop(□ (P -∗ fupd S d (E \ {name (PROP := PROP) k}) (E \ {name (PROP := PROP) k}) Q)))
    (hfresh : PredInfinite fun k =>
      k ∈ S ∧ name (PROP := PROP) k ∈ N ∧ admits (PROP := PROP) k (c k)) :
    □ (∀ k, P -∗ fupd S d (E \ {name (PROP := PROP) k}) (E \ {name (PROP := PROP) k}) Q) ∗ P ⊢
      fupd S d E E Q := by
  iintro ⟨#Hupd, HP⟩
  imod inv_alloc_dep c hfresh $$ [] with ⟨%k, %hk, #Ht⟩
  · iintro %k %_ _
    iapply (hc k).2
    imodintro
    iintro HP
    iapply Hupd $$ HP
  ihave %ha := tag_admits $$ Ht
  imod tag_acc (hS k ha) (hNE _ hk) $$ Ht with ⟨Hd, Hclose⟩
  icases (hc k).1 $$ Hd with #Hd
  imod Hd $$ HP with HQ
  imod Hclose $$ [Hd]
  · iapply (hc k).2 $$ Hd
  imodintro
  iexact HQ

end Basics.HeapLangBasic
end NoStepIndex

end
