module

public import NoStepIndex.HeapLang.HeapLang

/-! # HeapLang programs in the later-free program logic

Worked proofs in the proof mode, at the tower with any heap interface, under every bound and at
every decoder (`docs/two-foundations.md` §2). A sequential program under `pwp` and `twp`; a loop
that runs for ever, which satisfies every postcondition under the partial `pwp` by coinduction and
has no total `twp` at all; a countdown by induction; a cell shared with a forked thread, which
runs at the full mask, through an invariant; and an invariant whose label depends on the name it
is allocated at (`invAt_alloc_dep`), which stores an update that runs while the invariant is
open. The invariants are at labels of a rank `r` that the interpretation `D` reads as their
bodies; their rules ask that the bound contains `r` (`RankIn r β`, found by instance search) and
that the namespace is in the mask (`Model/Inv/Invariants.lean`). -/

@[expose] public section

namespace NoStepIndex
namespace Basics.HeapLangBasic
open Iris BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  [HeapG (IProp I B GF) Loc (Option Val)]
variable {β : Bound I} {d : Label I B GF U → IProp I B GF} {E : NSet Name}

/-! ## 1. A sequential program -/

/-- Allocate a cell, store into it, load it back. -/
def seq : Exp := hl(let x := ref(#0); x ← #42; !x)

theorem seq_pwp : ⊢ pwp β d ∅ ⊥ E seq (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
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

theorem seq_twp : ⊢ twp β d E seq (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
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

theorem loop_pwp {Φ : Val → IProp I B GF} : ⊢ pwp β d ∅ ⊥ E loopProg Φ :=
  gwp_of_pure_step_self loopProg_step

/-- Under the total `twp` the diverging program yields `False` inside a masked update (with world
satisfaction, which adequacy provides, `False` itself), by induction (`twp_ind`). -/
theorem loop_twp_false {Φ : Val → IProp I B GF} :
    twp β d E loopProg Φ ⊢ ∀ σ, stateInterp σ -∗ fupd β d E E iprop(False) := by
  refine Entails.trans (twp_ind (X := fun a => iprop(∀ σ, stateInterp σ -∗
    fupd β d a.1 a.1 iprop(⌜a.2.1 ≠ loopProg⌝))) ?_) ?_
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
    l ↦# (n : Int) ⊢ twp β d E hl(v(&countdown) #l) (fun _ => iprop(l ↦# (0 : Int))) := by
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

theorem par_pwp {D : (r : I) → LabelAt B GF U r → IProp I B GF} {r : I} [RankIn r β]
    {N : NSet Name} {c : Loc → LabelAt B GF U r} (hN : PredInfinite (· ∈ N)) (hNE : N ⊆ E)
    (hc : ∀ l, D r (c l) ⊣⊢ iprop(∃ n : Int, l ↦# n ∗ ⌜n = 0 ∨ n = 1⌝)) :
    ⊢ pwp β (dec D) ∅ ⊥ E par (fun v => iprop(⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝)) := by
  unfold par
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod invAt_alloc (c l) hN $$ [Hl] with #Hinv
  · iapply (hc l).2
    iexists 0
    iframe Hl
    ipureintro; exact Or.inl rfl
  hl_bind
  iapply gwp_fork
  · -- The forked thread, at the full mask: open, store `1`, close.
    imod invAt_acc (c l) (NSet.subset_univ N) $$ Hinv with ⟨Hd, Hclose⟩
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
    imod invAt_acc (c l) hNE $$ Hinv with ⟨Hd, Hclose⟩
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

/-! ## 5. An invariant whose label depends on its name

The label `x i` of the invariant allocated at the name `i` reads as an update stored at the mask
`E \ {i}`: it may open every invariant of `E` but those of the name `i`, its own among them
(`invAt_alloc_dep`). The tag of the name `i` gives the invariant in the namespace `{i}`
(`invAt_of_tagAt`), which is opened at the mask `E` and leaves `E \ {i}` (`invAt_acc`). -/

omit [HeapG (IProp I B GF) Loc (Option Val)] in
theorem stored_update_run {D : (r : I) → LabelAt B GF U r → IProp I B GF} {r : I} [RankIn r β]
    {N : NSet Name} {x : Name → LabelAt B GF U r} {P Q : IProp I B GF}
    (hN : PredInfinite (· ∈ N)) (hNE : N ⊆ E)
    (hx : ∀ i, D r (x i) ⊣⊢ iprop(□ (P -∗ fupd β (dec D) (E \ {i}) (E \ {i}) Q))) :
    □ (∀ i, P -∗ fupd β (dec D) (E \ {i}) (E \ {i}) Q) ∗ P ⊢ fupd β (dec D) E E Q := by
  iintro ⟨#Hupd, HP⟩
  imod invAt_alloc_dep x hN $$ [] with ⟨%i, %hi, #Ht⟩
  · iintro %i %_ _
    iapply (hx i).2
    imodintro
    iintro HP
    iapply Hupd $$ HP
  ihave #Hinv := invAt_of_tagAt (N := {i}) (Iris.Std.LawfulSet.mem_singleton.2 rfl) $$ Ht
  imod invAt_acc (x i) (NSet.singleton_subset (hNE _ hi)) $$ Hinv with ⟨Hd, Hclose⟩
  icases (hx i).1 $$ Hd with #Hd
  imod Hd $$ HP with HQ
  imod Hclose $$ [Hd]
  · iapply (hx i).2 $$ Hd
  imodintro
  iexact HQ

end Basics.HeapLangBasic
end NoStepIndex

end
