import NoStepIndex.HeapLang.HeapLang

/-! # HeapLang programs in the later-free program logic

Worked proofs in the proof mode, generic over the logic `PROP`, the registry, the domain `S`, the
decoder `d` and the heap interface: no model is needed. The partial weakest precondition is
`pwp S d ∅ ⊥`, against the empty interface, at the empty coinduction hypothesis.

1. `seq_pwp`, `seq_twp`: a sequential program (allocate, store, load) under `pwp` and `twp`;
2. `loop_pwp`: a program that loops forever satisfies every postcondition under the partial
   `pwp`, by coinduction (`gwp_of_pure_step_self`); `loop_twp_false`: under the total `twp` it
   has no weakest precondition at all (from any state interpretation, `twp` gives `False`), by
   induction (`twp_ind`);
3. `countdown_twp`: a loop that counts a cell down to zero, under `twp`, by induction on the
   initial value;
4. `par_pwp`: a cell shared with a forked thread through an invariant (`Model/Inv/Invariants.lean`),
   opened around atomic steps; the value the main thread reads is one of the two written;
5. `stored_update_run`: an invariant whose label names its own name (`inv_alloc_dep`) stores an
   update at the mask without that name, which runs while the invariant is open. -/

namespace NoStepIndex
namespace Basics.HeapLangBasic
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {E : NSet Nm}

/-! ## 1. A sequential program -/

/-- Allocate a cell, store into it, load it back. -/
def seqProg : Exp := hl(let x := ref(#0); x ← #42; !x)

/-- The sequential program returns `42`, under `pwp`. -/
theorem seq_pwp : ⊢ pwp S d ∅ ⊥ E seqProg (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
  unfold seqProg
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

/-- The sequential program returns `42`, under `twp`: the same proof with the `twp` laws. -/
theorem seq_twp : ⊢ twp S d E seqProg (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
  unfold seqProg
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
def loopV : Val := hl_val(rec f x := f x)

/-- The diverging program: it steps to itself. -/
def loopProg : Exp := hl(v(&loopV) #())

/-- The diverging program takes a pure step to itself. -/
theorem loopProg_step : loopProg -ᵖ-> loopProg :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta (f := .named "f") (x := .named "x")
    (e := .app (.var "f") (.var "x")) (v := hl_val(#()))) trivial

/-- Under the partial `pwp`, the diverging program satisfies every postcondition. By
coinduction, with the candidate "the configuration is that of `loopProg`": its one step returns
to it (`gwp_of_pure_step_self`). -/
theorem loop_pwp {Φ : Val → PROP} : ⊢ pwp S d ∅ ⊥ E loopProg Φ :=
  gwp_of_pure_step_self loopProg_step

/-- Under the total `twp`, the diverging program has no weakest precondition: from any state
interpretation it yields `False` (inside a masked update; with world satisfaction, which
adequacy provides, that is `False` itself). By induction: the step functional at `loopProg`
returns to `loopProg`. -/
theorem loop_twp_false {Φ : Val → PROP} :
    twp S d E loopProg Φ ⊢ ∀ σ, stateInterp σ -∗ fupd S d E E iprop(False) := by
  refine Entails.trans (twp_ind (X := fun a => iprop(∀ σ, stateInterp σ -∗
    fupd S d a.1 a.1 iprop(⌜a.2.1 ≠ loopProg⌝))) ?_) ?_
  · rintro ⟨E, e, Φ⟩
    by_cases he : e = loopProg
    · subst he
      iintro H %σ HSI
      imod wpPre_pure_step_elim loopProg_step $$ H HSI with ⟨HSI, H⟩
      iapply H
      iexact HSI
    · iintro - %σ -
      imodintro
      ipureintro
      exact he
  · iintro H %σ HSI
    imod H $$ HSI with %h
    exact absurd rfl h

/-! ## 3. A countdown loop, by induction -/

/-- Count the cell `l` down to zero. -/
def countdownV : Val :=
  hl_val(rec f l := let n := !l; if n = #0 then #() else (l ← n - #1; f l))

/-- The countdown terminates with the cell at zero: `twp`, by induction on the initial value. -/
theorem countdown_twp (n : Nat) (l : Loc) :
    l ↦# (n : Int) ⊢ twp S d E hl(v(&countdownV) #l) (fun _ => iprop(l ↦# (0 : Int))) := by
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
    isimp only [show decide (((k + 1 : Nat) : Int) = 0) = false from decide_eq_false (by omega)]
    hl_pures
    isimp only [show ((k + 1 : Nat) : Int) - 1 = k by omega]
    hl_bind
    iapply twp_store $$ Hl
    iintro Hl
    hl_pures
    iapply ih
    iexact Hl

/-! ## 4. A cell shared with a forked thread, through an invariant

The registry is arbitrary. The invariant of the cell `l` has the label `c l`, and the decoder
interprets it as "the cell holds `0` or `1`" (`hc`). Its namespace `N` lies in the domain `S` (the
forked thread runs at the mask `S`) and in the mask `E` of the main thread. `hfresh` is the
freshness hypothesis of `inv_alloc`. Each thread opens the invariant around its atomic access
(`imod` with `elimModal_fupd_gwp_atomic`) and closes it in the postcondition of that access. -/

/-- Allocate a cell holding `0`, fork a thread that stores `1` into it, load it. -/
def parProg : Exp := hl(let x := ref(#0); fork(x ← #1); !x)

/-- The main thread reads `0` or `1`. -/
theorem par_pwp {N : NSet Nm} {c : Loc → K} (hNS : NSet.Subset N S) (hNE : NSet.Subset N E)
    (hc : ∀ l, d (c l) ⊣⊢ iprop(∃ n : Int, l ↦# n ∗ ⌜n = 0 ∨ n = 1⌝))
    (hfresh : ∀ l (ls : List Nm), ∃ k, k ∉ ls ∧ S k ∧ N k ∧ admits (PROP := PROP) k (c l)) :
    ⊢ pwp S d ∅ ⊥ E parProg (fun v => iprop(⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝)) := by
  unfold parProg
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod inv_alloc (hfresh l) $$ [Hl] with #Hinv
  · iapply (hc l).2
    iexists 0
    isplitl [Hl]
    · iexact Hl
    · ipureintro; exact Or.inl rfl
  hl_bind
  iapply gwp_fork
  · -- The forked thread, at the mask `S`: open, store `1`, close.
    imod inv_acc (d := d) hNS hNS $$ Hinv with ⟨Hd, Hclose⟩
    icases (hc l).1 $$ Hd with ⟨%n, Hl, %_⟩
    iapply gwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iapply (hc l).2
      iexists 1
      isplitl [Hl]
      · iexact Hl
      · ipureintro; exact Or.inr rfl
    imodintro
    itrivial
  · -- The main thread: open, load, close with the value read.
    hl_pures
    imod inv_acc (d := d) hNS hNE $$ Hinv with ⟨Hd, Hclose⟩
    icases (hc l).1 $$ Hd with ⟨%n, Hl, %hn⟩
    iapply gwp_load $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iapply (hc l).2
      iexists n
      isplitl [Hl]
      · iexact Hl
      · ipureintro; exact hn
    imodintro
    ipureintro
    rcases hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ## 5. An invariant whose label names its own name

The registry is arbitrary. The label of the invariant depends on the name `k` it is registered
at (`c k`), and the decoder reads it as an update of `P` into `Q` stored at the mask `E ∖ {k}`
(`hc`): the update may open every invariant of `E` but its own, its siblings in `N` included.
Allocation chooses the name first and asks for the body at that name (`inv_alloc_dep`); opening
the invariant at its name (`inv_acc_raw`) leaves the mask `E ∖ {k}`, at which the stored update
runs. -/

omit [HeapG PROP Loc (Option Val)] in
/-- Store the update in the invariant of its own name, open the invariant and run the update
while it is open. -/
theorem stored_update_run {N : NSet Nm} {c : Nm → K} {P Q : PROP} (hNS : NSet.Subset N S)
    (hNE : NSet.Subset N E)
    (hc : ∀ k, d (c k) ⊣⊢ iprop(□ (P -∗ fupd S d (NSet.diff E (NSet.single k))
      (NSet.diff E (NSet.single k)) Q)))
    (hfresh : ∀ ls : List Nm, ∃ k, k ∉ ls ∧ S k ∧ N k ∧ admits (PROP := PROP) k (c k)) :
    □ (∀ k, P -∗ fupd S d (NSet.diff E (NSet.single k)) (NSet.diff E (NSet.single k)) Q) ∗ P ⊢
      fupd S d E E Q := by
  iintro ⟨#Hupd, HP⟩
  imod inv_alloc_dep c hfresh $$ [] with ⟨%k, %hk, #Ht⟩
  · iintro %k %_ _
    iapply (hc k).2
    imodintro
    iintro HP
    iapply Hupd
    iexact HP
  imod inv_acc_raw (d := d) (hNS k hk) (hNE k hk) $$ Ht with ⟨Hd, Hclose⟩
  icases (hc k).1 $$ Hd with #Hd
  imod Hd $$ HP with HQ
  imod Hclose $$ [Hd]
  · iapply (hc k).2
    iexact Hd
  imodintro
  iexact HQ

end Basics.HeapLangBasic
end NoStepIndex
