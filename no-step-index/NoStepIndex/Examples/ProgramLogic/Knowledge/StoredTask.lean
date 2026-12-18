module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.ProgramLogic.Combined.AtRank
public import NoStepIndex.Examples.Model.Ranks.Naturals
public import NoStepIndex.Examples.Model.Limits.FloorHandle

/-! # A task stored in the invariant it opens

Claims at a rank of the tower on HeapLang, with no formula language: the combination of
`docs/two-foundations.md` §4 for programs, and the test of `Claims.AtRank.fits_known`. The cell
`l`, under the invariant of the label `cell l` of rank `r`, holds a value `t` and `□ G t` at the
knowledge `G` (`cellInterp`); a task is what is known of the claims "`t #()` is safe" over the
names below `Rank.succ r` (`isTask`). A task fits at `Rank.succ r` (`fits_isTask`), so it is the
interpretation of a label of rank `r`, while the handle does not fit at `r` (`floor_cellInv`): a
specification that owns the handle is not a native body of rank `r`. The knot `λ _, (!#l) #()` is
a task (`knot_isTask`); the task that stores itself needs coinduction for one claim
(`storeSelf_isTask`); `main_safe` and `mainPar_safe` close them from the empty heap.

Main statements: `floor_cellInv`, `knot_isTask`, `main_safe`, `mainPar_safe`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Knowledge.StoredTask
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-! ## The setting: cells holding claims of a knowledge -/

/-- The labels of every rank: the cells; there is no native label. -/
inductive CellU (_ : Type) where
  /-- The label of the cell `l`. -/
  | cell (l : Loc)

/-- The ghost state: invariants whose labels are the cells. -/
abbrev CellGF : Type → Type := Over CellU RegF

/-- The algebra of the ghost state of these worlds; the type of every carrier mentions it. -/
scoped instance (priority := high) ghostAlg (X : Type) : UCMRA (CellGF X) := inferInstance

/-- The propositions of the example, over any base `B` with a heap. -/
abbrev WProp (I : Type) [Rank I] (B : Type) [UCMRA B] : Type := IProp I B CellGF

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The interpretation at the knowledge `G`: the cell `l` holds a value `t` together with a
persistent claim of `t`. (An `abbrev`, so that the proof mode sees the existential.) -/
abbrev cellInterp (G : Val → WProp I B) : (r : I) → LabelAt B CellGF CellU r → WProp I B
  | _, .cell l => iprop(∃ t : Val, l ↦ t ∗ □ G t)

theorem cellInterp_decBelow {G : Val → WProp I B} {b : I} (hG : FitsAll b G) :
    DecBelow (dec (cellInterp G)) b :=
  DecBelow.dec_of_fits fun _ x _ => by
    cases x with
    | cell l => exact Fits.exists fun t => (fits_pointsTo _ _ _).sep (hG t).intuitionistically

omit [HeapIn Loc (Option Val) B] in
/-- The invariant of the cell `l`: the label `cell l` at the rank `r`, in the namespace `N`. -/
abbrev cellInv (N : Name → Prop) (r : I) (l : Loc) : WProp I B := invAt N r (CellU.cell l)

variable {N : Name → Prop} {r : I} {l : Loc} {t : Val}

theorem cellInv_alloc {G : Val → WProp I B} {S E : NSet (IName I)} (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace r N) S) :
    cellInterp G r (.cell l) ⊢ fupd S (dec (cellInterp G)) E E (cellInv N r l) :=
  invAt_alloc (CellU.cell l) hN hNS

theorem cellInv_acc {G : Val → WProp I B} {S E : NSet (IName I)}
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    cellInv N r l ⊢ fupd S (dec (cellInterp G)) E (NSet.diff E (nspace r N))
      iprop(cellInterp G r (.cell l) ∗
        (cellInterp G r (.cell l) -∗
          fupd S (dec (cellInterp G)) (NSet.diff E (nspace r N)) E emp)) :=
  invAt_acc (CellU.cell l) hS hE

omit [HeapIn Loc (Option Val) B] in
/-- The floor at `r` of the handle of a cell of rank `r` is `False`: no proposition that fits
at `r` and entails the handle holds, so no native body of rank `r` owns it
(`Limits.FloorHandle.floor_invAt`). -/
theorem floor_cellInv : floor r (cellInv (B := B) N r l) ⊢ iprop(False) :=
  Limits.FloorHandle.floor_invAt

/-! ## Tasks: what is known at the rank `Rank.succ r` -/

/-- The claims of the rank `b`: a claim is a value `t`; it is about the call `t #()` at the mask
`below b`, with the postcondition `True`. (An `abbrev`, so that the proof mode sees the
projections.) -/
abbrev tasks (b : I) : Claims (WProp I B) (IName I) (Label I B CellGF CellU) Exp Val Val where
  dec G := dec (cellInterp G)
  mask _ := below b
  expr t := hl(v(&t) #())
  post _ _ _ := iprop(True)

theorem tasks_atRank (b : I) : (tasks (B := B) b).AtRank b where
  fits_wsat _ hG := haveI := cellInterp_decBelow hG; fits_wsat
  mask_subset _ := NSet.Subset.refl _
  fits_post _ _ _ _ := fits_true b
  fits_stateInterp σ := fits_heapInterp b (heapOf σ)
  fits_forkPost _ := fits_true b

/-- `t` is a task of the rank `r`: a claim that is known over the names below `Rank.succ r`. -/
def isTask (r : I) (t : Val) : WProp I B := (tasks (Rank.succ r)).known (below (Rank.succ r)) ∅ t

/-- The decoder of the development: the cells hold tasks. -/
abbrev taskDec (r : I) : Label I B CellGF CellU → WProp I B := dec (cellInterp (isTask r))

theorem fits_isTask : Fits (Rank.succ r) (isTask (B := B) r t) :=
  (tasks_atRank (Rank.succ r)).fits_known t

theorem isTask_pwp :
    isTask (B := B) r t ⊢ pwp (below (Rank.succ r)) (taskDec r) ∅ ⊥ (below (Rank.succ r))
      hl(v(&t) #()) (fun _ => iprop(True)) :=
  Claims.known_plain

/-! ## Running and storing the content of the cell -/

theorem gwp_run_cell_of {G : Val → WProp I B} {J : CallSpec (WProp I B) (IName I) Exp Val}
    {X Y : NSet (IName I) × Exp × (Val → WProp I B) → WProp I B}
    (hrun : ∀ t, G t ⊢ gwp (below (Rank.succ r)) (dec (cellInterp G)) J X Y (below (Rank.succ r))
      hl(v(&t) #()) (fun _ => iprop(True))) :
    cellInv N r l ⊢ gwp (below (Rank.succ r)) (dec (cellInterp G)) J X Y (below (Rank.succ r))
      hl((!#l) #()) (fun _ => iprop(True)) := by
  iintro #Hinv
  hl_bind
  imod cellInv_acc (G := G) (nspace_subset_below (Rank.lt_succ r))
    (nspace_subset_below (Rank.lt_succ r)) $$ Hinv with ⟨⟨%t, Hl, #Ht⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists t
    isplitl [Hl]
    · iexact Hl
    · iexact Ht
  imodintro
  iapply hrun
  iexact Ht

/-- Running the content of the cell against any call specification that contains the licence of
`G`:
all that is known of the claim `G t` read from the cell is that it can be run
(`Claims.gwp_run_post`). -/
theorem gwp_run_cell {G : Val → WProp I B} {J : CallSpec (WProp I B) (IName I) Exp Val}
    (hJ : (tasks (Rank.succ r)).licence G ≤ J)
    {X Y : NSet (IName I) × Exp × (Val → WProp I B) → WProp I B} :
    cellInv N r l ⊢ gwp (below (Rank.succ r)) (dec (cellInterp G)) J X Y (below (Rank.succ r))
      hl((!#l) #()) (fun _ => iprop(True)) :=
  gwp_run_cell_of fun _ =>
    (tasks (Rank.succ r)).gwp_run_post hJ (NSet.Subset.refl _) rfl

theorem run_cell_pwp :
    cellInv N r l ⊢ pwp (below (Rank.succ r)) (taskDec (B := B) r) ∅ ⊥ (below (Rank.succ r))
      hl((!#l) #()) (fun _ => iprop(True)) :=
  gwp_run_cell_of fun _ => isTask_pwp

theorem cellInv_alloc_task {E : NSet (IName I)} (hN : NSet.Infinite N) :
    iprop(l ↦ t ∗ □ isTask (B := B) r t) ⊢
      fupd (below (Rank.succ r)) (taskDec r) E E (cellInv N r l) :=
  (exists_intro (Ψ := fun t' => iprop(l ↦ t' ∗ □ isTask r t')) t).trans
    (cellInv_alloc hN (nspace_subset_below (Rank.lt_succ r)))

theorem gwp_store_task {J : CallSpec (WProp I B) (IName I) Exp Val}
    {X Y : NSet (IName I) × Exp × (Val → WProp I B) → WProp I B} {Φ : Val → WProp I B} :
    ⊢ cellInv N r l -∗ □ isTask r t -∗ Φ hl_val(#()) -∗
      gwp (below (Rank.succ r)) (taskDec r) J X Y (below (Rank.succ r)) hl(#l ← v(&t)) Φ := by
  iintro #Hinv #Ht HΦ
  imod cellInv_acc (G := isTask r) (nspace_subset_below (Rank.lt_succ r))
    (nspace_subset_below (Rank.lt_succ r)) $$ Hinv with ⟨⟨%t', Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists t
    isplitl [Hl]
    · iexact Hl
    · iexact Ht
  imodintro
  iexact HΦ

/-! ## Three tasks -/

/-- The knot: the task that runs whatever task the cell `l` holds. -/
def knot (l : Loc) : Val := hl_val(λ _, (!#l) #())

/-- The task that stores itself into the cell `l`. -/
def storeSelf (l : Loc) : Val := hl_val(rec f _ := #l ← f)

/-- The task that does nothing. -/
def skip : Val := hl_val(λ _, #())

theorem knot_def : knot l = hl_val(λ _, (!#l) #()) := rfl

theorem storeSelf_def : storeSelf l = hl_val(rec f _ := #l ← f) := rfl

/-- The knot is a task, from the handle of the cell: after the β-step it runs the content of the
cell (`gwp_run_cell`), whatever it is. -/
theorem knot_isTask : cellInv N r l ⊢ isTask (B := B) r (knot l) :=
  (tasks (Rank.succ r)).known_intro_pure_step (e' := hl((!#l) #()))
    purePrimStep_beta
    fun _ _ => gwp_run_cell CallSpec.le_union_left

/-- The self-storing task is a task, by coinduction for one claim (`Claims.known_cofix_pure_step`):
the claim that closes the invariant after the store is the one being proved. -/
theorem storeSelf_isTask : cellInv N r l ⊢ isTask (B := B) r (storeSelf l) := by
  refine (tasks (Rank.succ r)).known_cofix_pure_step (e' := hl(#l ← v(&(storeSelf l))))
    purePrimStep_beta fun G _ hP => ?_
  iintro #Hinv
  imod cellInv_acc (G := G) (nspace_subset_below (Rank.lt_succ r))
    (nspace_subset_below (Rank.lt_succ r)) $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists storeSelf l
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iapply hP
      iexact Hinv
  imodintro
  itrivial

theorem skip_isTask : ⊢ isTask (B := B) r skip :=
  (tasks (Rank.succ r)).known_intro_pure_step (e' := hl(#()))
    purePrimStep_beta
    fun _ _ => true_intro.trans (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(True)))

/-! ## A closed program: the knot through the store -/

/-- Allocate a cell holding `skip`, store the knot into it, and run the cell's content: a loop
through the store. -/
def main : Exp := hl(let l := ref(v(&skip)); l ← (λ _, (!l) #()); (!l) #())

theorem main_pwp (hN : NSet.Infinite N) :
    ⊢ pwp (below (Rank.succ r)) (taskDec (B := B) r) ∅ ⊥ (below (Rank.succ r)) main
      (fun _ => iprop(True)) := by
  unfold main
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod cellInv_alloc_task (N := N) (r := r) hN $$ [Hl] with #Hinv
  · isplitl [Hl]
    · iexact Hl
    · imodintro
      iapply skip_isTask
  hl_bind
  rw [← knot_def]
  iapply gwp_store_task $$ Hinv
  · imodintro
    iapply knot_isTask
    iexact Hinv
  hl_pures
  iapply run_cell_pwp
  iexact Hinv

/-- From the empty heap, no thread of `main` gets stuck (`pwp_adequacy_heap`, with the cell at
the rank `0`). -/
theorem main_safe (es' : List Exp) (σ' : State)
    (hsteps : ([main], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (pwp_adequacy_heap (S := below (Rank.succ (0 : Nat)))
    (d := taskDec (I := Nat) (B := HeapBase Unit) 0)
    (φ := fun _ => True) (main_pwp (N := fun _ => True) NSet.infinite_univ) es' σ' hsteps).1

/-! ## Two threads: one stores tasks for ever, the other runs the cell -/

/-- A thread that keeps storing tasks into the cell `l`: the self-storing task, then the knot,
for ever. -/
def storer : Val := hl_val(rec loop l := l ← (rec f _ := l ← f); l ← (λ _, (!l) #()); loop l)

/-- The coinduction hypothesis of the storer: its call at the cell `l`. -/
abbrev storerHyp (N : Name → Prop) (r : I) (l : Loc) :
    NSet (IName I) × Exp × (Val → WProp I B) → WProp I B := fun a =>
  iprop(⌜a = (below (Rank.succ r), hl(v(&storer) #l), fun _ => iprop(True))⌝ ∗ cellInv N r l)

theorem storerHyp_pwp (a : NSet (IName I) × Exp × (Val → WProp I B)) :
    storerHyp N r l a ⊢
      pwp (below (Rank.succ r)) (taskDec r) ∅ (storerHyp N r l) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hinv⟩
  subst ha
  hl_rec_release
  hl_pures
  hl_bind
  rw [← storeSelf_def]
  iapply gwp_store_task $$ Hinv
  · imodintro
    iapply storeSelf_isTask
    iexact Hinv
  hl_pures
  hl_bind
  rw [← knot_def]
  iapply gwp_store_task $$ Hinv
  · imodintro
    iapply knot_isTask
    iexact Hinv
  hl_pures
  iapply gwp_base
  isplitr
  · ipureintro; rfl
  · iexact Hinv

theorem storer_pwp :
    cellInv N r l ⊢ pwp (below (Rank.succ r)) (taskDec (B := B) r) ∅ ⊥ (below (Rank.succ r))
      hl(v(&storer) #l) (fun _ => iprop(True)) := by
  iintro #Hinv
  iapply pwp_pcoind (storerHyp_pwp (N := N) (r := r) (l := l))
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- Allocate a cell holding `skip`, fork the storer on it, and run the cell's content. -/
def mainPar : Exp := hl(let l := ref(v(&skip)); fork(v(&storer) l); (!l) #())

theorem mainPar_pwp (hN : NSet.Infinite N) :
    ⊢ pwp (below (Rank.succ r)) (taskDec (B := B) r) ∅ ⊥ (below (Rank.succ r)) mainPar
      (fun _ => iprop(True)) := by
  unfold mainPar
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod cellInv_alloc_task (N := N) (r := r) hN $$ [Hl] with #Hinv
  · isplitl [Hl]
    · iexact Hl
    · imodintro
      iapply skip_isTask
  hl_bind
  iapply gwp_fork
  · iapply storer_pwp
    iexact Hinv
  · hl_pures
    iapply run_cell_pwp
    iexact Hinv

/-- From the empty heap, however the storer and the reader interleave, no thread gets stuck
(`pwp_adequacy_heap`, with the cell at the rank `0`). -/
theorem mainPar_safe (es' : List Exp) (σ' : State)
    (hsteps : ([mainPar], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (pwp_adequacy_heap (S := below (Rank.succ (0 : Nat)))
    (d := taskDec (I := Nat) (B := HeapBase Unit) 0)
    (φ := fun _ => True) (mainPar_pwp (N := fun _ => True) NSet.infinite_univ) es' σ' hsteps).1

end Knowledge.StoredTask
end NoStepIndex

end
