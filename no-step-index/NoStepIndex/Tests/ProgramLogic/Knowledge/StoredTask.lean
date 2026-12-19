module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.ProgramLogic.Knowledge.AtRank
public import NoStepIndex.Limits.Model.FloorHandle
/-! # A task stored in the invariant it opens

Claims at a rank on HeapLang, with no formula: a task, known under `.rank (Rank.succ r)`, fits at
`Rank.succ r` (`fits_isTask`), so a label of rank `r` holds it, while the handle of the cell does
not fit at `r` (`floor_cellInv`); the knot and the task that stores itself are tasks. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Knowledge.StoredTask
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val)
open ToVal (ofVal)
open HeapLangNotation Ordinals

/-! ## The setting: heap cells holding claims of a knowledge -/

/-- The labels of every rank: the heap cells; there is no native label. -/
inductive CellU (_ : Type 1) : Type 1 where
  /-- The label of the heap cell `l`. -/
  | cell (l : Loc)

/-- The ghost state: invariants whose labels are the heap cells. -/
abbrev CellGF : Type 1 → Type 1 := Over CellU RegF

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapBase Unit

/-- The propositions of the example. -/
abbrev WProp : Type 1 := iProp Base CellGF

/-- The interpretation at `G`: the cell `l` holds a value `t` with a persistent claim of `t`; an
`abbrev`, so that the proof mode sees the existential. -/
abbrev cellInterp (G : Val → WProp) : (r : Ordinal.{0}) → LabelAt Base CellGF CellU r → WProp
  | _, .cell l => iprop(∃ t : Val, l ↦ t ∗ □ G t)

theorem cellInterp_decBelow {G : Val → WProp} {b : Ordinal.{0}} (hG : FitsAll b G) :
    DecBelow (dec (cellInterp G)) b :=
  DecBelow.dec_of_fits fun _ x _ => by
    cases x with
    | cell l => exact Fits.exists fun t => (fits_pointsTo _ _ _).sep (hG t).intuitionistically

/-- The invariant of the heap cell `l`: the label `cell l` at the rank `r`. -/
abbrev cellInv (N : NSet Name) (r : Ordinal.{0}) (l : Loc) : WProp := invAt N r (CellU.cell l)

variable {N : NSet Name} {r : Ordinal.{0}} {l : Loc} {t : Val} {β : Bound Ordinal.{0}}
  {E : NSet Name}

theorem cellInv_acc {D : (r : Ordinal.{0}) → LabelAt Base CellGF CellU r → WProp} [RankIn r β]
    (hNE : N ⊆ E) :
    cellInv N r l ⊢ fupd β (dec D) E (E \ N)
      iprop(D r (.cell l) ∗ (D r (.cell l) -∗ fupd β (dec D) (E \ N) E emp)) :=
  invAt_acc (CellU.cell l) hNE

theorem floor_cellInv : floor r (cellInv N r l) ⊢ iprop(False) :=
  Limits.Model.FloorHandle.floor_invAt

/-! ## Tasks: what is known under the bound `.rank (Rank.succ r)` -/

/-- The claims: `t` is about the call `t #()` at the full mask, with `True` before and after; an
`abbrev`, so that the proof mode sees the projections. -/
abbrev tasks : Claims Base CellGF CellU Exp Val Val where
  dec G := dec (cellInterp G)
  mask _ := ⊤
  expr t := hl(&t #())
  pre _ _ := iprop(True)
  post _ _ _ := iprop(True)

theorem tasks_atRank (b : Ordinal.{0}) : tasks.AtRank b where
  decBelow _ hG := cellInterp_decBelow hG
  fits_pre _ _ _ := fits_true b
  fits_post _ _ _ _ := fits_true b
  fits_stateInterp σ := fits_heapInterp (H := HeapLang.HeapF) b σ.heap
  fits_forkPost _ := fits_true b

/-- `t` is a task of the rank `r`: a claim that is known under the bound `.rank (Rank.succ r)`. -/
def isTask (r : Ordinal.{0}) (t : Val) : WProp := tasks.known (.rank (Rank.succ r)) ∅ t

theorem fits_isTask : Fits (Rank.succ r) (isTask r t) :=
  (tasks_atRank (Rank.succ r)).fits_known t

/-! ## Running the content of the heap cell -/

theorem gwp_run_cell_of {G : Val → WProp} [RankIn r β] {J : CallSpec Base CellGF Exp Val}
    {X Y : Conf Base CellGF Exp Val → WProp}
    (hrun : ∀ t, G t ⊢ gwp β (dec (cellInterp G)) J X Y ⊤ hl(&t #())
      (fun _ => iprop(True))) :
    cellInv N r l ⊢ gwp β (dec (cellInterp G)) J X Y ⊤ hl((!#l) #())
      (fun _ => iprop(True)) := by
  iintro #Hinv
  wp_bind
  imod cellInv_acc (D := cellInterp G) (NSet.subset_univ N) $$ Hinv with ⟨⟨%t, Hl, #Ht⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists t
    iframe Hl Ht
  imodintro
  iapply hrun $$ Ht

/-- All that is known of the claim `G t` read from the heap cell is that it can be run. -/
theorem gwp_run_cell {G : Val → WProp} [RankIn r β] {J : CallSpec Base CellGF Exp Val}
    (hJ : tasks.licence G ≤ J) {X Y : Conf Base CellGF Exp Val → WProp} :
    cellInv N r l ⊢ gwp β (dec (cellInterp G)) J X Y ⊤ hl((!#l) #())
      (fun _ => iprop(True)) :=
  gwp_run_cell_of fun _ => sep_true_mpr.trans (tasks.gwp_run_post hJ subset_refl rfl)

/-! ## Two tasks -/

/-- The knot: the task that runs whatever task the cell `l` holds. -/
def knot (l : Loc) : Val := hl_val(λ _, (!#l) #())

/-- The task that stores itself into the cell `l`. -/
def storeSelf (l : Loc) : Val := hl_val(rec f _ := #l ← f)

theorem knot_isTask : cellInv N r l ⊢ isTask r (knot l) :=
  tasks.known_intro_pure_step (e' := hl((!#l) #()))
    purePrimStep_beta
    fun _ _ => wand_intro (sep_elim_left.trans (gwp_run_cell CallSpec.le_union_left))

/-- By coinduction for one claim: the claim that closes the invariant is the one being proved. -/
theorem storeSelf_isTask : cellInv N r l ⊢ isTask r (storeSelf l) := by
  refine tasks.known_cofix_pure_step (e' := hl(#l ← &(storeSelf l)))
    purePrimStep_beta fun G _ hP => ?_
  iintro #Hinv -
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

end Tests.ProgramLogic.Knowledge.StoredTask
end NoStepIndex

end
