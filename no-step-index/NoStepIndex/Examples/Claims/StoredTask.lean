import NoStepIndex.Program.HeapLang
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Invariants
import NoStepIndex.Tower.HeapAdequacy
import NoStepIndex.Tower.Claims

/-! # A stored task

Draft. -/

noncomputable section

namespace NoStepIndex
namespace StoredTask
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation

/-- The application labels: one per cell. -/
inductive CellLabel where
  /-- The invariant of the cell `l`. -/
  | cell (l : Loc)

/-- The base algebra: the heap, and no further ghost state. -/
abbrev TBase : Type := HeapCam Loc (Option Val) × Unit

/-- The application labels of every rank: the cells, whatever the native carrier. -/
abbrev TU : Type → Type := fun _ => CellLabel

/-- The propositions of the example. -/
abbrev TProp (I : Type) [Rank I] : Type := IProp I TBase TU

variable {I : Type} [Rank I]

/-- The decoder at the knowledge `G`. -/
abbrev cellDec (G : Val → TProp I) : (r : I) → TU (Carrier TBase TU r) → TProp I
  | r, .cell l => iprop(∃ t : Val, l ↦ t ∗ □ floor (Rank.succ r) (G t))

/-- The decoder is stratified at every knowledge. -/
instance cellDec_stratified (G : Val → TProp I) : Stratified (cellDec G) where
  fits r u := by
    cases u with
    | cell l => exact Fits.exists fun _ => (fits_pointsTo _ _ _).sep fits_floor.intuitionistically

/-- The invariant of the cell `l`. -/
abbrev cellInv (N : Name → Prop) (r : I) (l : Loc) : TProp I := invU N r (CellLabel.cell l)

/-- The claims of the level `b`. -/
abbrev tasks (b : I) : Claims (TProp I) (IName I) (Label I TBase TU) Exp Val Val where
  dec G := dec (cellDec G)
  mask _ := cut b
  expr t := hl(v(&t) #())
  post _ _ _ := iprop(True)

/-- The claims of the level `b` are at the level `b`. -/
theorem tasks_atLevel (b : I) : (tasks b).AtLevel b where
  wsat _ _ := fits_wsat
  mask _ := NSet.Subset.refl _
  post _ _ _ _ := fits_true b
  state σ := fits_heapInterp b (heapOf σ)
  fork _ := fits_true b

/-- `t` is a task of the rank `r`. -/
def isTask (r : I) (t : Val) : TProp I := (tasks (Rank.succ r)).knownAt (Rank.succ r) t

/-- The decoder of the development. -/
abbrev taskDec (r : I) : Label I TBase TU → TProp I := dec (cellDec (isTask r))

variable {N : Name → Prop} {r : I} {l : Loc} {t : Val}

theorem fits_isTask : Fits (Rank.succ r) (isTask r t) :=
  (tasks_atLevel (Rank.succ r)).fits_knownAt t

theorem isTask_pwp :
    isTask r t ⊢ pwp (cut (Rank.succ r)) (taskDec r) ∅ ⊥ (cut (Rank.succ r)) hl(v(&t) #())
      (fun _ => iprop(True)) :=
  (tasks_atLevel (Rank.succ r)).knownAt_pwp (J' := ∅) (c := t)

theorem isTask_floor : floor (Rank.succ r) (isTask r t) = isTask r t :=
  floor_of_fits fits_isTask

theorem cellDec_isTask :
    cellDec (isTask r) r (.cell l) ⊣⊢ iprop(∃ t, l ↦ t ∗ □ isTask r t) := by
  show iprop(∃ t, l ↦ t ∗ □ floor (Rank.succ r) (isTask r t)) ⊣⊢ _
  simp only [isTask_floor]
  exact .rfl

theorem isTask_intro {P : TProp I} {e' : Exp} (hstep : hl(v(&t) #()) -ᵖ-> e')
    (h : ∀ G, FitsAll (Rank.succ r) G → (∀ t, isTask r t ⊢ G t) →
      P ⊢ pwp (cut (Rank.succ r)) (dec (cellDec G)) ((tasks (Rank.succ r)).runSpec G).iface ⊥
        (cut (Rank.succ r)) e' (fun _ => iprop(True))) :
    P ⊢ isTask r t :=
  Claims.knownAt_intro (A := tasks (Rank.succ r)) (b := Rank.succ r) (c := t) fun G hG hle =>
    (h G hG hle).trans (Claims.valid_of_pure_step (A := tasks (Rank.succ r)) (c := t) hstep)

theorem isTask_coind {X : Val → TProp I}
    (h : ∀ G, FitsAll (Rank.succ r) G → (∀ t, X t ⊢ G t) → (∀ t, isTask r t ⊢ G t) →
      ∀ t, X t ⊢ (tasks (Rank.succ r)).valid (cut (Rank.succ r)) G t) (t : Val) :
    X t ⊢ isTask r t :=
  Claims.knownAt_coind h t

theorem isTask_fix {P : TProp I} {e' : Exp} (hstep : hl(v(&t) #()) -ᵖ-> e')
    (h : ∀ G, FitsAll (Rank.succ r) G → (P ⊢ G t) → (∀ t, isTask r t ⊢ G t) →
      P ⊢ pwp (cut (Rank.succ r)) (dec (cellDec G)) ((tasks (Rank.succ r)).runSpec G).iface ⊥
        (cut (Rank.succ r)) e' (fun _ => iprop(True))) :
    P ⊢ isTask r t := by
  have hP : P ⊢ iprop(⌜t = t⌝ ∗ P) :=
    emp_sep.2.trans (sep_mono_left (pure_intro (PROP := TProp I) rfl))
  refine hP.trans (isTask_coind (X := fun c => iprop(⌜c = t⌝ ∗ P)) (fun G hG hX hle c => ?_) t)
  iintro ⟨%hc, HP⟩
  subst hc
  have hv := (h G hG (hP.trans (hX c)) hle).trans
    (Claims.valid_of_pure_step (A := tasks (Rank.succ r)) (S := cut (Rank.succ r)) (G := G)
      (c := c) hstep)
  iapply hv
  iexact HP

/-- Allocation of the invariant of the cell `l`. -/
theorem cellInv_alloc {G : Val → TProp I} {S E : NSet (IName I)} (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace r N) S) :
    cellDec G r (.cell l) ⊢ fupd S (dec (cellDec G)) E E (cellInv N r l) :=
  invU_alloc (U := TU) (D := cellDec G) (CellLabel.cell l) hN hNS

/-- The accessor of the invariant of the cell `l`. -/
theorem cellInv_acc {G : Val → TProp I} {S E : NSet (IName I)}
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    cellInv N r l ⊢ fupd S (dec (cellDec G)) E (NSet.diff E (nspace r N))
      iprop(cellDec G r (.cell l) ∗
        (cellDec G r (.cell l) -∗ fupd S (dec (cellDec G)) (NSet.diff E (nspace r N)) E emp)) :=
  invU_acc (U := TU) (D := cellDec G) (CellLabel.cell l) hS hE

theorem gwp_run_cell {G : Val → TProp I} {J : Iface (TProp I) (IName I) Exp Val}
    (hJ : ((tasks (Rank.succ r)).runSpec G).iface ≤ J)
    {r' g' : NSet (IName I) × Exp × (Val → TProp I) → TProp I} :
    cellInv N r l ⊢ gwp (cut (Rank.succ r)) (dec (cellDec G)) J r' g' (cut (Rank.succ r))
      hl((!#l) #()) (fun _ => iprop(True)) := by
  iintro #Hinv
  hl_bind
  imod cellInv_acc (G := G) (nspace_subset_cut (Rank.lt_succ r))
    (nspace_subset_cut (Rank.lt_succ r)) $$ Hinv with ⟨⟨%t, Hl, #Ht⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists t
    isplitl [Hl]
    · iexact Hl
    · iexact Ht
  imodintro
  iapply Claims.gwp_run (A := tasks (Rank.succ r)) (c := t) hJ (NSet.Subset.refl _) rfl
  isplitl []
  · iapply floor_elim
    iexact Ht
  · iintro %v -
    itrivial

theorem run_cell_pwp :
    cellInv N r l ⊢ pwp (cut (Rank.succ r)) (taskDec r) ∅ ⊥ (cut (Rank.succ r)) hl((!#l) #())
      (fun _ => iprop(True)) :=
  (gwp_run_cell (G := isTask r) (r' := ⊥) (g' := ⊥) (fun _ _ => .rfl)).trans
    (tasks_atLevel (Rank.succ r)).knownAt_consistent.pwp_close

/-- The task that runs whatever task the cell `l` holds. -/
def knotV (l : Loc) : Val := hl_val(λ _, (!#l) #())

/-- A task that stores itself in the cell `l`. -/
def storeSelfV (l : Loc) : Val := hl_val(rec f _ := #l ← f)

/-- The task that does nothing. -/
def skipV : Val := hl_val(λ _, #())

theorem knot_isTask : cellInv N r l ⊢ isTask r (knotV l) :=
  isTask_intro (e' := hl((!#l) #())) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun _ _ _ => gwp_run_cell (fun _ _ => .rfl)

theorem storeSelf_isTask : cellInv N r l ⊢ isTask r (storeSelfV l) := by
  refine isTask_fix (e' := hl(#l ← v(&(storeSelfV l))))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G hG hP _ => ?_
  have hG' : cellInv N r l ⊢ iprop(□ floor (Rank.succ r) (G (storeSelfV l))) := by
    rw [floor_of_fits (hG _)]
    iintro #Hinv
    imodintro
    iapply hP
    iexact Hinv
  iintro #Hinv
  imod cellInv_acc (G := G) (nspace_subset_cut (Rank.lt_succ r))
    (nspace_subset_cut (Rank.lt_succ r)) $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists storeSelfV l
    isplitl [Hl]
    · iexact Hl
    · iapply hG'
      iexact Hinv
  imodintro
  itrivial

theorem skip_isTask : ⊢ isTask r skipV :=
  isTask_intro (e' := hl(#())) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun _ _ _ => true_intro.trans (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(True)))

/-- Allocate a cell holding `skip`, store the knot into it, and run the cell's content. -/
def main : Exp := hl(let l := ref(v(&skipV)); l ← (λ _, (!l) #()); (!l) #())

theorem main_pwp (hN : NSet.Infinite N) :
    ⊢ pwp (cut (Rank.succ r)) (taskDec r) ∅ ⊥ (cut (Rank.succ r)) main (fun _ => iprop(True)) := by
  unfold main
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod cellInv_alloc (G := isTask r) (l := l) (E := cut (Rank.succ r)) hN
    (nspace_subset_cut (Rank.lt_succ r)) $$ [Hl] with #Hinv
  · iapply cellDec_isTask.2
    iexists skipV
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iapply skip_isTask
  hl_bind
  imod cellInv_acc (G := isTask r) (nspace_subset_cut (Rank.lt_succ r))
    (nspace_subset_cut (Rank.lt_succ r)) $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iapply cellDec_isTask.2
    iexists knotV l
    isplitl [Hl]
    · unfold knotV
      iexact Hl
    · imodintro
      iapply knot_isTask
      iexact Hinv
  imodintro
  hl_pures
  iapply run_cell_pwp
  iexact Hinv

theorem main_safe (es' : List Exp) (σ' : State)
    (hsteps : ([main], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (pwp_adequacy_heap (S := cut (Rank.succ (0 : Nat))) (d := taskDec (I := Nat) 0)
    (φ := fun _ => True) (main_pwp (N := fun _ => True) NSet.infinite_univ) es' σ' hsteps).1

end StoredTask
end NoStepIndex

end
