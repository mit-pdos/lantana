module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy

/-! # HeapLang programs in the later-free program logic

A test of the laws of HeapLang (`HeapLang/Laws.lean`) and of its adequacy at the weakest
preconditions of the tower, partial and total, over any base with a heap, under every bound and at
every decoder (`docs/two-foundations.md` §2), in the proof mode. A sequential program under `pwp`
and `twp`; a loop that runs for ever, which satisfies every postcondition under the partial `pwp` by
coinduction and has no total `twp` at all, and a family of such loops, by coinduction over the
family (`gwp_cofix_map`); a countdown by induction; a cell shared with a forked
thread, which runs at the full mask, through an invariant; an invariant whose label depends on the
name it is allocated at (`invAt_alloc_dep`), which stores an update that runs while the invariant is
open; and a load of a location of the initial state, safe from the points-to assertion that adequacy
gives (`load_safe`). The invariants are at labels of a rank `r` that the interpretation `D` reads as
their bodies; their rules ask that the bound contains `r` (`RankIn r β`, found by instance search)
and that the namespace is in the mask (`Model/Inv/Invariants.lean`). -/

@[expose] public section

namespace NoStepIndex
namespace Tests.ProgramLogic.WeakestPre.HeapLangBasic
open Iris BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapIn Loc (Option Val) B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF} {E : NSet Name}

/-! ## 1. A sequential program -/

/-- Allocate a cell, store into it, load it back. -/
def seq : Exp := hl(let x := ref(#0); x ← #42; !x)

theorem seq_pwp : ⊢ pwp β d ∅ ⊥ E seq (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
  unfold seq
  wp_bind
  iapply gwp_alloc
  iintro %l Hl
  wp_pures
  wp_bind
  iapply gwp_store $$ Hl
  iintro Hl
  wp_pures
  iapply gwp_load $$ Hl
  iintro Hl
  ipureintro
  rfl

theorem seq_twp : ⊢ twp β d E seq (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
  unfold seq
  wp_bind
  iapply twp_alloc
  iintro %l Hl
  wp_pures
  wp_bind
  iapply twp_store $$ Hl
  iintro Hl
  wp_pures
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

theorem loop_pwp {Φ : Val → iProp B GF} : ⊢ pwp β d ∅ ⊥ E loopProg Φ :=
  gwp_of_pure_step_self loopProg_step

/-- The function that counts up forever: `countUp #n` calls `countUp #(n + 1)`. -/
def countUp : Val := hl_val(rec f n := f (n + #1))

/-- Every `countUp #n` satisfies every postcondition, by coinduction over the family of the
loops (`gwp_cofix_map`): after a step, `countUp #n` is the member at `n + 1`. -/
theorem countUp_pwp {Φ : Val → iProp B GF} (n : Int) :
    ⊢ pwp β d ∅ ⊥ E hl(v(&countUp) #n) Φ :=
  gwp_cofix_map (P := fun _ => emp) (E := fun _ => E) (e := fun m : Int => hl(v(&countUp) #m))
    (Φ := fun _ => Φ) (fun g _ hg m => by
      iintro -
      wp_rec
      wp_pures
      iapply gwp_base
      iapply hg (m + 1)
      iempintro) n

/-- Under the total `twp` the diverging program yields `False` inside a masked update (with world
satisfaction, which adequacy provides, `False` itself), by induction (`twp_ind`). -/
theorem loop_twp_false {Φ : Val → iProp B GF} :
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
    wp_rec
    wp_bind
    iapply twp_load $$ Hl
    iintro Hl
    wp_pures
    iexact Hl
  | succ k ih =>
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    iintro Hl
    wp_rec
    wp_bind
    iapply twp_load $$ Hl
    iintro Hl
    wp_pures
    isimp only [hdec]
    wp_bind
    iapply twp_store $$ Hl
    iintro Hl
    wp_pures
    iapply ih $$ Hl

/-! ## 4. A cell shared with a forked thread, through an invariant

Each thread opens the invariant of the cell around its atomic access; the forked thread runs at
the full mask `NSet.univ`, which contains every namespace. -/

/-- Allocate a cell holding `0`, fork a thread that stores `1` into it, load it. -/
def par : Exp := hl(let x := ref(#0); fork(x ← #1); !x)

theorem par_pwp {D : (r : Ordinal.{0}) → LabelAt B GF U r → iProp B GF} {r : Ordinal.{0}}
    [RankIn r β] (N : NSet Name) [InfiniteNames N] {c : Loc → LabelAt B GF U r} (hNE : N ⊆ E)
    (hc : ∀ l, D r (c l) ⊣⊢ iprop(∃ n : Int, l ↦# n ∗ ⌜n = 0 ∨ n = 1⌝)) :
    ⊢ pwp β (dec D) ∅ ⊥ E par (fun v => iprop(⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝)) := by
  unfold par
  wp_bind
  iapply gwp_alloc
  iintro %l Hl
  wp_pures
  imod invAt_alloc (c l) N $$ [Hl] with #Hinv
  · iapply (hc l).2
    iexists 0
    iframe Hl
    ipureintro; exact Or.inl rfl
  wp_bind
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
    wp_pures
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

omit [HeapIn Loc (Option Val) B] in
theorem stored_update_run {D : (r : Ordinal.{0}) → LabelAt B GF U r → iProp B GF}
    {r : Ordinal.{0}} [RankIn r β] (N : NSet Name) [InfiniteNames N]
    {x : Name → LabelAt B GF U r} {P Q : iProp B GF} (hNE : N ⊆ E)
    (hx : ∀ i, D r (x i) ⊣⊢ iprop(□ (P -∗ fupd β (dec D) (E \ {i}) (E \ {i}) Q))) :
    □ (∀ i, P -∗ fupd β (dec D) (E \ {i}) (E \ {i}) Q) ∗ P ⊢ fupd β (dec D) E E Q := by
  iintro ⟨#Hupd, HP⟩
  imod invAt_alloc_dep x N $$ [] with ⟨%i, %hi, #Ht⟩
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

/-! ## 6. A location of the initial state

Adequacy gives the proof the points-to assertions of distinct locations that the initial state
holds, at their contents (`pwp_adequacy_heap_pointsTo`, `HeapLang/Adequacy.lean`), so a program
may read a location it has not allocated. -/

/-- Load the location `l`. -/
def load (l : Loc) : Exp := hl(!#l)

/-- From every state that holds `v` at `l`, no thread of `load l` is ever stuck, and if the main
thread returns, it returns `v`: the proof starts from `l ↦ v`. -/
theorem load_safe {d' : Label Ordinal.{0} (HeapBase Unit) GF U → iProp (HeapBase Unit) GF}
    (σ : State) (l : Loc) (v : Val) (hσ : heapOf σ l = some (some v)) :
    Adequate (load l) σ (fun w => w = v) :=
  pwp_adequacy_heap_pointsTo (d := d') (β := ⊤) (ls := [l])
    (List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩)
    (fun l' hl' => by rw [List.mem_singleton.1 hl', hσ]; exact Option.some_ne_none _) <| by
    iintro Hls
    icases BigSepL.bigSepL_singleton.1 $$ Hls with ⟨%o, %ho, Hl⟩
    rw [hσ] at ho
    cases ho
    unfold load
    iapply gwp_load $$ Hl
    iintro Hl
    ipureintro
    rfl

end Tests.ProgramLogic.WeakestPre.HeapLangBasic
end NoStepIndex

end
