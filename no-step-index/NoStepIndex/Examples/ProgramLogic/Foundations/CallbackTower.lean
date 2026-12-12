module

public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Model.Saved.Saved
public import NoStepIndex.ProgramLogic.Combined.Claims
public import NoStepIndex.Examples.ProgramLogic.Foundations.Callback

/-! # The callback in the tower

The callback of `NoStepIndex/Examples/ProgramLogic/Foundations/Callback.lean` in the tower of
worlds, where stratification meets consistent knowledge. The proof of the callback is the one of
that file; this file realizes its interface and shows what the tower adds.

**The layout.** The world is the tower at the ranks `Nat`, over any base `B` with a heap, with the
ghost state of invariants whose names are locations at every rank, and of saved propositions over
the same names (`Logic`). The layout of rank `r` (`cells r`) has the domain `cut (Rank.succ r)`,
the namespace of the names of rank `r`, and the label of the cell `l` is the name `l` of rank `r`.
Its decoder at a knowledge `G` interprets the name `l` of rank `s` as the body of the cell at `G`
floored at `Rank.succ s` (`cellDec G`): the floor makes it stratified at every knowledge
(`cellDec_stratified`). The claims are at the level `Rank.succ r` (`level`), so every global
knowledge fits at `Rank.succ r` (`Claims.AtLevel.fits_global`); at a knowledge that fits, the
floor at rank `r` disappears and the decoder is the body (`read_supported`). So the layout
realizes the interface (`realizes`), and the program is safe (`demo_safe`) by the same proof,
`Realizes.demo_closed`.

**What the tower adds.** The body of a cell at what is known is stored in two ways
(`both_routes`, by `two_routes` of `NoStepIndex/Model/Combined/Support.lean`): as the meaning of
the name of the cell at rank `r`, and natively at `Rank.succ r`, where it fits. A client that
owns a private proposition `P` that fits at `Rank.succ r` keeps it next to a task `t`, in the
package `package r P t = P ∗ □ (cells r).task t`, which fits at `Rank.succ r` too (`higher`). So
the body of a cell, by its name, and the package, natively, are saved side by side (`save_both`),
and the package is kept in a native invariant one rank up (`outer`): allocated from the package
(`outer_alloc`), and opened to run the task over the cut at `Rank.succ (Rank.succ r)`
(`outer_run`). The client chooses `P` after the tasks are fixed: no name is added for it, and no
equation of the callback is solved again.

| Statement | Here |
|---|---|
| the decoder is stratified at every knowledge | `cellDec_stratified` |
| the claims are at the level `Rank.succ r` | `level` |
| at a knowledge that fits, the floor disappears | `read_supported` |
| the layout realizes the interface | `realizes` |
| `demo` is safe from the empty heap | `demo_safe` |
| the body at what is known: a name at `r`, native at `Rank.succ r` | `both_routes` |
| a private proposition next to a task fits at `Rank.succ r` | `higher` |
| save the body by its name, and the package natively | `save_both` |
| allocate the invariant of the package one rank up | `outer_alloc` |
| open it and run the task | `outer_run` |

The closed statement `demo_safe` fixes the base `Base`, the heap and no further first-order ghost
state; everything else holds at any base with a heap. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Foundations.CallbackTower
open Callback
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-- The base of the closed statement: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapCam Loc (Option Val) × Unit

/-- The signature: the names of every rank are the locations, whatever the native carrier. -/
abbrev CellU : Type → Type := fun _ => Loc

/-- The ghost state: invariants whose names are `CellU`, and saved propositions over the same
names. -/
abbrev CellGF : Type → Type := GProd (Over CellU RegF) (GNamed (Over CellU SavedF))

/-- The propositions: the tower at the ranks `Nat`, over the base `B`, with the ghost state
`CellGF`. -/
abbrev Logic (B : Type) [UCMRA B] : Type := IProp Nat B CellGF

variable {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The decoder at the knowledge `G`: the name `l` of rank `s` is the body of the cell `l` at `G`
floored at `Rank.succ s`. -/
abbrev cellDec (G : Val → Logic B) (s : Nat) (l : CellU (Carrier B CellGF s)) : Logic B :=
  Layout.body (fun t => floor (Rank.succ s) (G t)) l

/-- The decoder is stratified at every knowledge: the floor fits. -/
instance cellDec_stratified (G : Val → Logic B) : Stratified (cellDec G) where
  fits _ _ := Fits.exists fun _ => (fits_pointsTo _ _ _).sep fits_floor.intuitionistically

variable (r : Nat)

/-- The layout of rank `r`: the domain is the cut at `Rank.succ r`, the namespace the names of
rank `r`, the label of the cell `l` the name `l` of rank `r`, and the decoder at `G` is
`cellDec G`. -/
abbrev cells : Layout (Logic B) (IName Nat) (Label Nat B CellGF CellU) where
  domain := cut (Rank.succ r)
  ns := nspace r NSet.univ
  code l := ⟨r, .inr l⟩
  decode G := dec (cellDec G)

/-- **The claims are at the level `Rank.succ r`**: world satisfaction over the cut at the decoder
of every knowledge fits (`fits_wsat`), and so do the heap and the postconditions. -/
theorem level : (cells (B := B) r).tasks.AtLevel (Rank.succ r) where
  wsat _ _ := fits_wsat
  mask _ := NSet.Subset.refl _
  post _ _ _ _ := fits_true _
  state σ := fits_heapInterp _ (heapOf σ)
  fork _ := fits_true _

/-- **At a knowledge that fits, the floor disappears**: the decoder at the name `l` of rank `r`
is the body of the cell. -/
theorem read_supported (G : Val → Logic B) (hG : FitsAll (Rank.succ r) G) (l : Loc) :
    cellDec G r l = Layout.body G l := by
  have e : (fun t => floor (Rank.succ r) (G t)) = G := funext fun t => floor_of_fits (hG t)
  change Layout.body (fun t => floor (Rank.succ r) (G t)) l = Layout.body G l
  rw [e]

/-- **The layout realizes the interface**: every global knowledge fits at `Rank.succ r`, where
the floor disappears. -/
theorem realizes : (cells (B := B) r).Realizes where
  subset := nspace_subset_cut (Rank.lt_succ r)
  fresh l := nspace_fresh (B := B) (GF := CellGF) (U := CellU) NSet.infinite_univ
    (nspace_subset_cut (Rank.lt_succ r)) (.inr l)
  read G hG := read_supported r G ((level r).fits_global hG)

include r in
/-- **The program is safe** from the empty heap, at the base `Base`: no thread ever gets stuck.
The proof is `Realizes.demo_closed`, the one of the interface. -/
theorem demo_safe (es : List Exp) (σ : State)
    (hsteps : ([demo], (default : State)) -·->ₜₚ* (es, σ)) :
    ∀ t ∈ es, NotStuck (t, σ) :=
  (pwp_adequacy_heap (S := (cells (B := Base) r).domain)
    (d := (cells r).decode (cells r).task) (φ := fun _ => True)
    (realizes r).demo_closed es σ hsteps).1

/-! ## What the tower adds -/

/-- The decoder of the development: the cells hold tasks. -/
abbrev taskDec : (s : Nat) → CellU (Carrier B CellGF s) → Logic B :=
  cellDec (cells r).task

/-- **Two routes.** The body of the cell `l` at what is known is the meaning of the name `l` of
rank `r`, and it fits at `Rank.succ r`, where it is stored natively (`two_routes`). -/
theorem both_routes (l : Loc) :
    Storable (taskDec (B := B) r) r (Layout.body (cells r).task l) ∧
      Fits (Rank.succ r) (Layout.body (cells (B := B) r).task l) :=
  two_routes (V := (cells r).tasks.valid (cells r).domain ∅) (r := r) cellDec l
    (fun G => Layout.body G l) (fun _ h => (level r).fits_valid (J := ∅) h)
    (fun G h => read_supported r G h l)
    fun _ h => Fits.exists fun t => (fits_pointsTo _ _ _).sep (h t).intuitionistically

/-- The package of a client: a private proposition `P` next to the task `t`. -/
abbrev package (P : Logic B) (t : Val) : Logic B := iprop(P ∗ □ (cells r).task t)

/-- **A private proposition next to a task**: for any `P` that fits at `Rank.succ r`, the package
of `P` and the task `t` fits at `Rank.succ r`. -/
theorem higher (P : Logic B) (hP : Fits (Rank.succ r) P) (t : Val) :
    Fits (Rank.succ r) (package r P t) :=
  hP.sep (((level r).fits_known (J := ∅) t).intuitionistically)

/-- **Save both**: the body of the cell `l` at what is known, by its name at rank `r`, and the
package of a private proposition `P` and the task `t`, natively at `Rank.succ r`. -/
theorem save_both (l : Loc) (t : Val) (P : Logic B) (hP : Fits (Rank.succ r) P) :
    ⊢ |==> ∃ γ γ', savedProp (taskDec r) r γ (Layout.body (cells r).task l) ∗
      savedProp (taskDec r) (Rank.succ r) γ' (package r P t) := by
  imod savedProp_alloc (both_routes r l).1 with ⟨%γ, H⟩
  imod savedProp_alloc (D := taskDec r) (storable_of_fits (higher r P hP t)) with ⟨%γ', H'⟩
  imodintro
  iexists γ, γ'
  iframe H H'

/-! ## A client one rank up -/

/-- The package has the rank `Rank.succ r` when `P` has it (`higher`). -/
instance package_hasRank (P : Logic B) [hP : HasRank P (Rank.succ r)] (t : Val) :
    HasRank (package r P t) (Rank.succ r) :=
  ⟨higher r P hP.fits t⟩

/-- The invariant of the client: the package, natively, at the rank `Rank.succ r`. -/
abbrev outer (P : Logic B) [HasRank P (Rank.succ r)] (t : Val) : Logic B :=
  invP NSet.univ (package r P t) (r := Rank.succ r)

/-- The domain of the client: the cut at `Rank.succ (Rank.succ r)`, which holds the invariants of
the cells and the invariant of the client. -/
abbrev outerDomain : NSet (IName Nat) := cut (Rank.succ (Rank.succ r))

variable (P : Logic B) [HasRank P (Rank.succ r)] (t : Val)

/-- **Allocate the invariant of the client** from its package, over its domain. -/
theorem outer_alloc :
    package r P t ⊢ fupd (outerDomain r) (dec (taskDec r)) (outerDomain r) (outerDomain r)
      (outer r P t) :=
  invP_alloc NSet.infinite_univ (nspace_subset_cut (Rank.lt_succ _))

/-- **Run the task of the client**: open its invariant, keep the task, close the invariant with
the package, and run the task over the domain of the client (`pwp_weaken_cut`). -/
theorem outer_run :
    outer r P t ⊢ pwp (outerDomain r) (dec (taskDec r)) ∅ ⊥ (outerDomain r) hl(v(&t) #())
      (fun _ => iprop(True)) := by
  iintro #H
  iapply fupd_gwp
  have inc : NSet.Subset (nspace (Rank.succ r) NSet.univ) (outerDomain r) :=
    nspace_subset_cut (Rank.lt_succ _)
  imod invP_acc (D := taskDec r) (P := package r P t) inc inc $$ H with ⟨⟨HP, #HT⟩, Hclose⟩
  imod Hclose $$ [HP]
  · unfold package
    iframe HP HT
  imodintro
  have lift : (cells (B := B) r).closed hl(v(&t) #()) ⊢
      pwp (outerDomain r) (dec (taskDec r)) ∅ ⊥ (outerDomain r) hl(v(&t) #())
        (fun _ => iprop(True)) :=
    pwp_weaken_cut (Rank.le_succ (Rank.succ r)) (fun _ _ => .rfl)
      (cut_mono (Rank.le_succ (Rank.succ r)))
  iapply lift
  iapply Layout.run_task (L := cells (B := B) r)
  iexact HT

end Foundations.CallbackTower
end NoStepIndex

end

end
