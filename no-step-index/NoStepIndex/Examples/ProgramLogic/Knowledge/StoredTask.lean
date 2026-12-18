module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.ProgramLogic.Combined.AtRank
public import NoStepIndex.Examples.Model.Limits.FloorHandle

/-! # A task stored in the invariant it opens

Claims at a rank of the tower on HeapLang, with no formula language: the combination of
`docs/two-foundations.md` §4 for programs, and the test of `Claims.AtRank.fits_known`. The heap
cell `l`, under the invariant of the label `cell l` of rank `r`, holds a value `t` and `□ G t` at
the knowledge `G` (`cellInterp`). The claims "`t #()` is safe" are at the full mask; a task is a
claim that is known under the bound `.rank (Rank.succ r)` (`isTask`), the one bound that the
development names, because the tasks are stored in the invariants of rank `r`. A task fits at
`Rank.succ r` (`fits_isTask`), so it is the interpretation of a label of rank `r`, while the handle
does not fit at `r` (`floor_cellInv`): a specification that owns the handle is not a native body of
rank `r`. The rules of the heap cells hold under every bound that contains the rank `r`
(`RankIn r β`, found by instance search): under `.rank (Rank.succ r)` in the proofs of the tasks,
and under the top in the closed programs, which run a stored task there (`gwp_mono_bound`). The
knot `λ _, (!#l) #()` is a task (`knot_isTask`); the task that stores itself needs coinduction for
one claim (`storeSelf_isTask`); `main_safe` and `mainPar_safe` close them from the empty heap.

Main statements: `floor_cellInv`, `knot_isTask`, `main_safe`, `mainPar_safe`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Knowledge.StoredTask
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation Ordinals

universe u

/-! ## The setting: heap cells holding claims of a knowledge -/

/-- The labels of every rank: the heap cells; there is no native label. -/
inductive CellU (_ : Type u) : Type u where
  /-- The label of the heap cell `l`. -/
  | cell (l : Loc)

/-- The ghost state: invariants whose labels are the heap cells. -/
abbrev CellGF : Type u → Type u := Over CellU.{u} RegF

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapBase Unit

/-- The propositions of the example. -/
abbrev WProp (I : Type u) [Rank I] : Type u := IProp I Base CellGF

variable {I : Type u} [Rank I]

/-- The interpretation at the knowledge `G`: the heap cell `l` holds a value `t` together with a
persistent claim of `t`. (An `abbrev`, so that the proof mode sees the existential.) -/
abbrev cellInterp (G : Val → WProp I) : (r : I) → LabelAt Base CellGF CellU r → WProp I
  | _, .cell l => iprop(∃ t : Val, l ↦ t ∗ □ G t)

theorem cellInterp_decBelow {G : Val → WProp I} {b : I} (hG : FitsAll b G) :
    DecBelow (dec (cellInterp G)) b :=
  DecBelow.dec_of_fits fun _ x _ => by
    cases x with
    | cell l => exact Fits.exists fun t => (fits_pointsTo _ _ _).sep (hG t).intuitionistically

/-- The invariant of the heap cell `l`: the label `cell l` at the rank `r`, in the namespace
`N`. -/
abbrev cellInv (N : NSet Name) (r : I) (l : Loc) : WProp I := invAt N r (CellU.cell l)

variable {N : NSet Name} {r : I} {l : Loc} {t : Val} {β : Bound I} {E : NSet Name}

theorem cellInv_alloc {G : Val → WProp I} [RankIn r β] (hN : PredInfinite (· ∈ N)) :
    cellInterp G r (.cell l) ⊢ fupd (below β) (dec (cellInterp G)) E E (cellInv N r l) :=
  invAt_alloc (CellU.cell l) hN

theorem cellInv_acc {D : (r : I) → LabelAt Base CellGF CellU r → WProp I} [RankIn r β]
    (hNE : N ⊆ E) :
    cellInv N r l ⊢ fupd (below β) (dec D) E (E \ N)
      iprop(D r (.cell l) ∗ (D r (.cell l) -∗ fupd (below β) (dec D) (E \ N) E emp)) :=
  invAt_acc (CellU.cell l) hNE

/-- The floor at `r` of the handle of a heap cell of rank `r` is `False`: no proposition that fits
at `r` and entails the handle holds, so no native body of rank `r` owns it
(`Limits.FloorHandle.floor_invAt`). -/
theorem floor_cellInv : floor r (cellInv N r l) ⊢ iprop(False) :=
  Limits.FloorHandle.floor_invAt

/-! ## Tasks: what is known under the bound `.rank (Rank.succ r)` -/

/-- The claims: a claim is a value `t`; it is about the call `t #()` at the full mask, with the
postcondition `True`. (An `abbrev`, so that the proof mode sees the projections.) -/
abbrev tasks : Claims (WProp I) Name (Label I Base CellGF CellU) Exp Val Val where
  dec G := dec (cellInterp G)
  mask _ := NSet.univ
  expr t := hl(v(&t) #())
  post _ _ _ := iprop(True)

/-- The claims are at every rank `b`: under the bound `.rank b`, world satisfaction at a knowledge
that fits at `b` fits at `b`. -/
theorem tasks_atRank (b : I) : (tasks (I := I)).AtRank b where
  fits_wsat _ hG := haveI := cellInterp_decBelow hG; fits_wsat
  fits_post _ _ _ _ := fits_true b
  fits_stateInterp σ := fits_heapInterp b (heapOf σ)
  fits_forkPost _ := fits_true b

/-- `t` is a task of the rank `r`: a claim that is known under the bound `.rank (Rank.succ r)`. -/
def isTask (r : I) (t : Val) : WProp I := tasks.known (below (.rank (Rank.succ r))) ∅ t

/-- The decoder of the development: the heap cells hold tasks. -/
abbrev taskDec (r : I) : Label I Base CellGF CellU → WProp I := dec (cellInterp (isTask r))

theorem fits_isTask : Fits (Rank.succ r) (isTask r t) :=
  (tasks_atRank (Rank.succ r)).fits_known t

theorem isTask_pwp :
    isTask r t ⊢ pwp (below (.rank (Rank.succ r))) (taskDec r) ∅ ⊥ NSet.univ hl(v(&t) #())
      (fun _ => iprop(True)) :=
  Claims.known_plain

/-! ## Running and storing the content of the heap cell -/

theorem gwp_run_cell_of {G : Val → WProp I} [RankIn r β] {J : CallSpec (WProp I) Name Exp Val}
    {X Y : Conf (WProp I) Name Exp Val → WProp I}
    (hrun : ∀ t, G t ⊢ gwp (below β) (dec (cellInterp G)) J X Y NSet.univ hl(v(&t) #())
      (fun _ => iprop(True))) :
    cellInv N r l ⊢ gwp (below β) (dec (cellInterp G)) J X Y NSet.univ hl((!#l) #())
      (fun _ => iprop(True)) := by
  iintro #Hinv
  hl_bind
  imod cellInv_acc (D := cellInterp G) (NSet.subset_univ N) $$ Hinv with ⟨⟨%t, Hl, #Ht⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists t
    iframe Hl Ht
  imodintro
  iapply hrun $$ Ht

/-- Running the content of the heap cell against any call specification that contains the
licence of `G`: all that is known of the claim `G t` read from the heap cell is that it can be run
(`Claims.gwp_run_post`). -/
theorem gwp_run_cell {G : Val → WProp I} [RankIn r β] {J : CallSpec (WProp I) Name Exp Val}
    (hJ : tasks.licence G ≤ J) {X Y : Conf (WProp I) Name Exp Val → WProp I} :
    cellInv N r l ⊢ gwp (below β) (dec (cellInterp G)) J X Y NSet.univ hl((!#l) #())
      (fun _ => iprop(True)) :=
  gwp_run_cell_of fun _ => tasks.gwp_run_post hJ subset_refl rfl

/-- The closed run of the content of the heap cell, under the top: the task read from the heap
cell is known under the bound `.rank (Rank.succ r)`, and runs under the top (`gwp_mono_bound`). -/
theorem run_cell_pwp :
    cellInv N r l ⊢ pwp (below ⊤) (taskDec r) ∅ ⊥ NSet.univ hl((!#l) #()) (fun _ => iprop(True)) :=
  gwp_run_cell_of fun _ => isTask_pwp.trans gwp_mono_bound

theorem cellInv_alloc_task [RankIn r β] (hN : PredInfinite (· ∈ N)) :
    iprop(l ↦ t ∗ □ isTask r t) ⊢ fupd (below β) (taskDec r) E E (cellInv N r l) :=
  (exists_intro (Ψ := fun t' => iprop(l ↦ t' ∗ □ isTask r t')) t).trans (cellInv_alloc hN)

theorem gwp_store_task [RankIn r β] {J : CallSpec (WProp I) Name Exp Val}
    {X Y : Conf (WProp I) Name Exp Val → WProp I} {Φ : Val → WProp I} :
    ⊢ cellInv N r l -∗ □ isTask r t -∗ Φ hl_val(#()) -∗
      gwp (below β) (taskDec r) J X Y NSet.univ hl(#l ← v(&t)) Φ := by
  iintro #Hinv #Ht HΦ
  imod cellInv_acc (D := cellInterp (isTask r)) (NSet.subset_univ N) $$ Hinv
    with ⟨⟨%t', Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists t
    iframe Hl Ht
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

/-- The knot is a task, from the handle of the heap cell: after the β-step it runs the content of
the heap cell (`gwp_run_cell`), whatever it is. -/
theorem knot_isTask : cellInv N r l ⊢ isTask r (knot l) :=
  tasks.known_intro_pure_step (e' := hl((!#l) #()))
    purePrimStep_beta
    fun _ _ => gwp_run_cell CallSpec.le_union_left

/-- The self-storing task is a task, by coinduction for one claim (`Claims.known_cofix_pure_step`):
the claim that closes the invariant after the store is the one being proved. -/
theorem storeSelf_isTask : cellInv N r l ⊢ isTask r (storeSelf l) := by
  refine tasks.known_cofix_pure_step (e' := hl(#l ← v(&(storeSelf l))))
    purePrimStep_beta fun G _ hP => ?_
  iintro #Hinv
  imod cellInv_acc (D := cellInterp G) (NSet.subset_univ N) $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists storeSelf l
    iframe Hl
    imodintro
    iapply hP $$ Hinv
  imodintro
  itrivial

theorem skip_isTask : ⊢ isTask r skip :=
  tasks.known_intro_pure_step (e' := hl(#()))
    purePrimStep_beta
    fun _ _ => true_intro.trans (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(True)))

/-! ## A closed program: the knot through the store -/

/-- Allocate a heap cell holding `skip`, store the knot into it, and run the cell's content: a
loop through the store. -/
def main : Exp := hl(let l := ref(v(&skip)); l ← (λ _, (!l) #()); (!l) #())

/-- The closed program, under the top, with the heap cell at any rank `r`. -/
theorem main_pwp (hN : PredInfinite (· ∈ N)) :
    ⊢ pwp (below ⊤) (taskDec r) ∅ ⊥ NSet.univ main (fun _ => iprop(True)) := by
  unfold main
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod cellInv_alloc_task (N := N) (r := r) hN $$ [Hl] with #Hinv
  · iframe Hl
    imodintro
    iapply skip_isTask
  hl_bind
  rw [← knot_def]
  iapply gwp_store_task $$ Hinv
  · imodintro
    iapply knot_isTask $$ Hinv
  hl_pures
  iapply run_cell_pwp $$ Hinv

/-- From the empty heap, no thread of `main` gets stuck (`pwp_adequacy_heap`, with the heap cell
at the rank `0`). -/
theorem main_safe : Adequate main default fun _ => True :=
  pwp_adequacy_heap (φ := fun _ => True) (main_pwp (r := (0 : Ordinal.{0})) NSet.predInfinite_univ)

/-! ## Two threads: one stores tasks for ever, the other runs the heap cell -/

/-- A thread that keeps storing tasks into the heap cell `l`: the self-storing task, then the
knot, for ever. -/
def storer : Val := hl_val(rec loop l := l ← (rec f _ := l ← f); l ← (λ _, (!l) #()); loop l)

/-- The coinduction hypothesis of the storer: its call at the heap cell `l`, at the full mask. -/
abbrev storerHyp (N : NSet Name) (r : I) (l : Loc) : Conf (WProp I) Name Exp Val → WProp I :=
  fun a => iprop(⌜a = (NSet.univ, hl(v(&storer) #l), fun _ => iprop(True))⌝ ∗ cellInv N r l)

theorem storerHyp_pwp [RankIn r β] (a : Conf (WProp I) Name Exp Val) :
    storerHyp N r l a ⊢ pwpConf (below β) (taskDec r) ∅ (storerHyp N r l) a := by
  iintro ⟨%ha, #Hinv⟩
  subst ha
  hl_rec_release
  hl_pures
  hl_bind
  rw [← storeSelf_def]
  iapply gwp_store_task $$ Hinv
  · imodintro
    iapply storeSelf_isTask $$ Hinv
  hl_pures
  hl_bind
  rw [← knot_def]
  iapply gwp_store_task $$ Hinv
  · imodintro
    iapply knot_isTask $$ Hinv
  hl_pures
  iapply gwp_base
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- The storer, under every bound that contains the rank of the heap cell: it stores tasks and
runs none. -/
theorem storer_pwp [RankIn r β] :
    cellInv N r l ⊢ pwp (below β) (taskDec r) ∅ ⊥ NSet.univ hl(v(&storer) #l)
      (fun _ => iprop(True)) := by
  iintro #Hinv
  iapply pwp_pcoind (storerHyp_pwp (N := N) (r := r) (l := l) (β := β))
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- Allocate a heap cell holding `skip`, fork the storer on it, and run the cell's content. -/
def mainPar : Exp := hl(let l := ref(v(&skip)); fork(v(&storer) l); (!l) #())

/-- The closed program with two threads, under the top; the storer is forked at the full
mask. -/
theorem mainPar_pwp (hN : PredInfinite (· ∈ N)) :
    ⊢ pwp (below ⊤) (taskDec r) ∅ ⊥ NSet.univ mainPar (fun _ => iprop(True)) := by
  unfold mainPar
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod cellInv_alloc_task (N := N) (r := r) hN $$ [Hl] with #Hinv
  · iframe Hl
    imodintro
    iapply skip_isTask
  hl_bind
  iapply gwp_fork
  · iapply storer_pwp $$ Hinv
  · hl_pures
    iapply run_cell_pwp $$ Hinv

/-- From the empty heap, however the storer and the reader interleave, no thread gets stuck
(`pwp_adequacy_heap`, with the heap cell at the rank `0`). -/
theorem mainPar_safe : Adequate mainPar default fun _ => True :=
  pwp_adequacy_heap (φ := fun _ => True)
    (mainPar_pwp (r := (0 : Ordinal.{0})) NSet.predInfinite_univ)

end Knowledge.StoredTask
end NoStepIndex

end
