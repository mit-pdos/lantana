module

public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.Ghost.Saved
public import NoStepIndex.ProgramLogic.Combined.AtLevel
public import NoStepIndex.Examples.ProgramLogic.Foundations.Callback

/-! # The callback in the tower

The callback of `Examples/ProgramLogic/Foundations/Callback.lean` in the tower of worlds, where
stratification meets consistent knowledge (`docs/two-foundations.md` §4). The layout of rank `r`
has the domain `below (Rank.succ r)`, and its decoder reads the knowledge itself at a cell of
every rank; at a knowledge that fits at `b` it fits below `b` (`cellDec_decBelow`), so the claims
are at the level `Rank.succ r` (`level`), the layout realizes the interface by definition
(`realizes`), and the program is safe by the proof of the interface (`demo_safe`).

What the tower adds: the labels are the cells beside the native labels (`WithNative CellU`), so
the body of a cell at what is known is stored both as the meaning of the label of the cell at
rank `r` and natively one rank up (`both_routes`). A client chooses a private proposition `P`
that fits at `Rank.succ r` after the tasks are fixed, keeps it next to a task in a native
invariant one rank up (`outer_alloc`) and runs the task from it (`outer_run`): no label is added
for `P`, and no equation of the callback is solved again. Everything but `demo_safe` holds at any
base with a heap.

Main statements: `level`, `realizes`, `demo_safe`, `both_routes`, `outer_run`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Foundations.CallbackTower
open Foundations.Callback
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-- The labels of the cells: the locations, at every rank. -/
abbrev CellU : Type → Type := fun _ => Loc

/-- The ghost state: invariants and saved propositions whose labels are the cells and the native
labels. -/
abbrev CellGF : Type → Type :=
  GProd (Over (WithNative CellU) RegF) (GNamed (Over (WithNative CellU) SavedF))

/-- The propositions: the tower at the ranks `Nat`, over the base `B`, with the ghost state
`CellGF`. -/
abbrev Logic (B : Type) [UCMRA B] : Type := IProp Nat B CellGF

variable {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The meaning of the cells at the knowledge `G`: the label `l` of every rank is the body of the
cell `l` at `G`. -/
abbrev cellDec (G : Val → Logic B) (s : Nat) (l : LabelAt B CellGF CellU s) : Logic B :=
  Layout.body G l

/-- The interpretation of the world at the knowledge `G`: `cellDec G` on the cells, the lift on
the native labels. -/
abbrev worldDec (G : Val → Logic B) : (s : Nat) → LabelAt B CellGF (WithNative CellU) s → Logic B :=
  WithNative.extend (cellDec G)

theorem cellDec_decBelow {G : Val → Logic B} {b : Nat} (hG : FitsAll b G) :
    DecBelow (dec (worldDec G)) b :=
  DecBelow.extend_of_fits fun _ _ _ =>
    Fits.exists fun t => (fits_pointsTo _ _ _).sep (hG t).intuitionistically

variable (r : Nat)

/-- The layout of rank `r`: the domain is `below (Rank.succ r)`, the namespace the names of
rank `r`, the label of the cell `l` the label `.inr l` of rank `r`, and the decoder at `G` is
`worldDec G`. -/
abbrev cells : Layout (Logic B) (IName Nat) (Label Nat B CellGF (WithNative CellU)) where
  domain := below (Rank.succ r)
  ns := nspace r NSet.univ
  code l := ⟨r, .inr l⟩
  decode G := dec (worldDec G)

/-- The claims are at the level `Rank.succ r`: world satisfaction over the names below
`Rank.succ r` at the decoder of a knowledge that fits there fits (`fits_wsat`). -/
theorem level : (cells (B := B) r).tasks.AtLevel (Rank.succ r) where
  wsat _ hG := haveI := cellDec_decBelow hG; fits_wsat
  mask _ := NSet.Subset.refl _
  post _ _ _ _ := fits_true _
  state σ := fits_heapInterp _ (heapOf σ)
  fork _ := fits_true _

/-- The layout realizes the interface: the decoder at the label of a cell is its body, by
definition. -/
theorem realizes : (cells (B := B) r).Realizes where
  subset := nspace_subset_below (Rank.lt_succ r)
  fresh l := nspace_fresh (B := B) (GF := CellGF) (U := WithNative CellU) NSet.infinite_univ
    (nspace_subset_below (Rank.lt_succ r)) (.inr l)
  read _ _ _ := rfl

include r in
/-- From the empty heap no thread of `demo` gets stuck, at the base `HeapBase Unit`, by the proof
of the interface (`Realizes.demo_closed`). -/
theorem demo_safe (es : List Exp) (σ : State)
    (hsteps : ([demo], (default : State)) -·->ₜₚ* (es, σ)) :
    ∀ t ∈ es, NotStuck (t, σ) :=
  (pwp_adequacy_heap (S := (cells (B := HeapBase Unit) r).domain)
    (d := (cells r).decode (cells r).task) (φ := fun _ => True)
    (realizes r).demo_closed es σ hsteps).1

/-! ## What the tower adds -/

/-- The interpretation of the development: the cells hold tasks. -/
abbrev taskDec : (s : Nat) → LabelAt B CellGF (WithNative CellU) s → Logic B :=
  worldDec (cells r).task

/-- Two routes: the body of the cell `l` at what is known is the meaning of the label `.inr l` of
rank `r`, and it fits at `Rank.succ r` (`two_routes`), where the native labels store what fits
(`storable_of_fits`). -/
theorem both_routes (l : Loc) :
    Storable (taskDec (B := B) r) r (Layout.body (cells r).task l) ∧
      Fits (Rank.succ r) (Layout.body (cells (B := B) r).task l) :=
  two_routes (V := (cells r).tasks.valid (cells r).domain ∅) (r := r) worldDec (.inr l)
    (fun G => Layout.body G l) (fun _ h => (level r).fits_valid h) (fun _ _ => rfl)
    fun _ h => Fits.exists fun t => (fits_pointsTo _ _ _).sep (h t).intuitionistically

/-- The package of a client: a private proposition `P` next to the task `t`. -/
abbrev package (P : Logic B) (t : Val) : Logic B := iprop(P ∗ □ (cells r).task t)

theorem higher (P : Logic B) (hP : Fits (Rank.succ r) P) (t : Val) :
    Fits (Rank.succ r) (package r P t) :=
  hP.sep (((level r).fits_known t).intuitionistically)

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

/-- The domain of the client: the names below `Rank.succ (Rank.succ r)`, which holds the invariants
of the cells and the invariant of the client. -/
abbrev outerDomain : NSet (IName Nat) := below (Rank.succ (Rank.succ r))

variable (P : Logic B) [HasRank P (Rank.succ r)] (t : Val)

theorem outer_alloc :
    package r P t ⊢ fupd (outerDomain r) (dec (taskDec r)) (outerDomain r) (outerDomain r)
      (outer r P t) :=
  invP_alloc NSet.infinite_univ (nspace_subset_below (Rank.lt_succ _))

/-- Run the task of the client: open its invariant, keep the task, close the invariant, and run
the task over the domain of the client (`pwp_weaken_below`). -/
theorem outer_run :
    outer r P t ⊢ pwp (outerDomain r) (dec (taskDec r)) ∅ ⊥ (outerDomain r) hl(v(&t) #())
      (fun _ => iprop(True)) := by
  iintro #H
  iapply fupd_gwp
  have inc : NSet.Subset (nspace (Rank.succ r) NSet.univ) (outerDomain r) :=
    nspace_subset_below (Rank.lt_succ _)
  imod invP_acc (D := taskDec r) (P := package r P t) inc inc $$ H with ⟨⟨HP, #HT⟩, Hclose⟩
  imod Hclose $$ [HP]
  · unfold package
    iframe HP HT
  imodintro
  have lift : (cells (B := B) r).closed hl(v(&t) #()) ⊢
      pwp (outerDomain r) (dec (taskDec r)) ∅ ⊥ (outerDomain r) hl(v(&t) #())
        (fun _ => iprop(True)) :=
    pwp_weaken_below (Rank.le_succ (Rank.succ r)) (CallSpec.le_refl _)
      (below_mono (Rank.le_succ (Rank.succ r)))
  iapply lift
  iapply Layout.run_task (L := cells (B := B) r)
  iexact HT

end Foundations.CallbackTower
end NoStepIndex

end

end
