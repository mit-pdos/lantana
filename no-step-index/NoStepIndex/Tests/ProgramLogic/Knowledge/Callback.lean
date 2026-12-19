module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.Model.Ghost.Saved
public import NoStepIndex.ProgramLogic.Knowledge.AtRank

/-! # A callback that stores itself in an invariant of the tower

A callback that stores itself in a heap cell and runs the previous occupant, a task by coinduction
for one claim (`exchange_isTask`); the body of a cell is stored both by its label and natively one
rank up (`both_routes`), where a client keeps a private proposition with a task (`outer_run`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Knowledge.Callback
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation Ordinals

/-! ## The programs -/

/-- The callback of the cell `l`: it puts itself in the cell and calls the previous occupant. -/
def exchange (l : Loc) : Val := hl_val(rec self _ := xchg(#l, self) #())

/-- The callback that does nothing. -/
def skip : Val := hl_val(λ _, #())

/-- Allocate a heap cell holding `skip`, call its callback once, then call its occupant. -/
def demo : Exp :=
  hl(let l := ref(&skip); (rec self _ := xchg(l, self) #()) #(); (!l) #())

/-! ## The setting: heap cells holding tasks -/

/-- The labels of the heap cells: the locations, at every rank. -/
abbrev CellU : Type 1 → Type 1 := fun _ => ULift Loc

/-- The ghost state: invariants and saved propositions at the heap cells and the native labels. -/
abbrev CellGF : Type 1 → Type 1 :=
  GProd (Over (WithNative CellU) RegF) (GNamed (Over (WithNative CellU) SavedF))

/-- The propositions over the base `B`, with the ghost state `CellGF`. -/
abbrev WProp (B : Type) [UCMRA B] : Type 1 := iProp B CellGF

variable {B : Type} [UCMRA B] [HeapLangIn B]

/-- The body of the heap cell `l` at `G`: it holds `t` and the persistent claim `G t`. -/
abbrev body (G : Val → WProp B) (l : Loc) : WProp B := iprop(∃ t : Val, l ↦ t ∗ □ G t)

/-- The interpretation of the heap cells at `G`: at every rank, the body of the cell. -/
abbrev cellInterp (G : Val → WProp B) (s : Ordinal.{0}) (x : LabelAt B CellGF CellU s) : WProp B :=
  body G x.down

/-- The interpretation at `G`: `cellInterp G` on the heap cells, the lift on the native labels. -/
abbrev worldInterp (G : Val → WProp B) :
    (s : Ordinal.{0}) → LabelAt B CellGF (WithNative CellU) s → WProp B :=
  WithNative.extend (cellInterp G)

theorem worldInterp_decBelow {G : Val → WProp B} {b : Ordinal.{0}} (hG : FitsAll b G) :
    DecBelow (dec (worldInterp G)) b :=
  DecBelow.extend_of_fits fun _ _ _ =>
    Fits.exists fun t => (fits_pointsTo _ _ _).sep (hG t).intuitionistically

/-- The claims: `t` is about the call `t #()` at the full mask, with `True` before and after; an
`abbrev`, so that the proof mode sees the projections. -/
abbrev tasks : Claims B CellGF (WithNative CellU) Exp Val Val where
  dec G := dec (worldInterp G)
  mask _ := ⊤
  expr t := hl(&t #())
  pre _ _ := iprop(True)
  post _ _ _ := iprop(True)

theorem tasks_atRank (b : Ordinal.{0}) : (tasks (B := B)).AtRank b where
  decBelow _ hG := worldInterp_decBelow hG
  fits_pre _ _ _ := fits_true _
  fits_post _ _ _ _ := fits_true _
  fits_stateInterp σ := fits_heapInterp (H := HeapLang.HeapF) _ σ.heap
  fits_forkPost _ := fits_true _

/-- `t` is a task of the rank `r`: a claim known under the bound `.rank (Rank.succ r)`. -/
def isTask (r : Ordinal.{0}) : Val → WProp B := tasks.known (.rank (Rank.succ r)) ∅

/-- The interpretation of the development: the heap cells hold tasks. -/
abbrev taskInterp (r : Ordinal.{0}) :
    (s : Ordinal.{0}) → LabelAt B CellGF (WithNative CellU) s → WProp B :=
  worldInterp (isTask r)

/-- The handle of the heap cell `l`: the invariant of the label `.inr ⟨l⟩` of rank `r`. -/
abbrev handle (r : Ordinal.{0}) (l : Loc) : WProp B := invAt ⊤ r (.inr ⟨l⟩)

variable {r : Ordinal.{0}} {l : Loc} {t : Val} {β : Bound Ordinal.{0}}

theorem handle_acc [RankIn r β] {G : Val → WProp B} :
    handle r l ⊢ fupd β (dec (worldInterp G)) ⊤ (⊤ \ ⊤)
      iprop(body G l ∗
        (body G l -∗ fupd β (dec (worldInterp G)) (⊤ \ ⊤) ⊤ emp)) :=
  invAt_acc (D := worldInterp G) (.inr ⟨l⟩) subset_refl

theorem isTask_pwp :
    isTask (B := B) r t ⊢ pwp (.rank (Rank.succ r)) (dec (taskInterp r)) ∅ ⊥ ⊤ hl(&t #())
      (fun _ => iprop(True)) :=
  Claims.known_plain.trans (sep_true_mpr.trans wand_elim_left)

/-- By coinduction for one claim: the invariant is closed with the claim being proved, and the
previous occupant, maybe the same callback, runs through the licence. -/
theorem exchange_isTask : handle (B := B) r l ⊢ isTask r (exchange l) := by
  refine tasks.known_cofix_pure_step (e' := hl(xchg(#l, &(exchange l)) #()))
    purePrimStep_beta fun G _ hself => ?_
  iintro #H -
  wp_bind
  imod handle_acc (G := G) $$ H with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_xchg $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists exchange l
    iframe Hl
    imodintro
    iapply hself $$ H
  imodintro
  iapply (sep_true_mpr.trans (tasks.gwp_run_post (c := v) CallSpec.le_union_left subset_refl rfl))
    $$ Hv

/-! ## Two routes of storage -/

theorem both_routes (r : Ordinal.{0}) (l : Loc) :
    Storable (taskInterp (B := B) r) r (body (isTask r) l) ∧
      Fits (Rank.succ r) (body (isTask (B := B) r) l) :=
  storable_and_fits_known (V := tasks.valid (.rank (Rank.succ r)) ∅) (r := r) worldInterp
    (.inr ⟨l⟩) (fun G => body G l) (fun _ h => (tasks_atRank (Rank.succ r)).fits_valid h)
    (fun _ _ => rfl) fun _ h =>
      Fits.exists fun t => (fits_pointsTo _ _ _).sep (h t).intuitionistically

variable (r) in
/-- The package of a client: a private proposition `P` next to the task `t`. -/
abbrev package (P : WProp B) (t : Val) : WProp B := iprop(P ∗ □ isTask r t)

theorem fits_package (P : WProp B) (hP : Fits (Rank.succ r) P) (t : Val) :
    Fits (Rank.succ r) (package r P t) :=
  hP.sep (((tasks_atRank (Rank.succ r)).fits_known t).intuitionistically)

theorem save_both (l : Loc) (t : Val) (P : WProp B) (hP : Fits (Rank.succ r) P) :
    ⊢ |==> ∃ γ γ', savedProp (taskInterp r) r γ .discard (body (isTask r) l) ∗
      savedProp (taskInterp r) (Rank.succ r) γ' .discard (package r P t) := by
  imod savedProp_alloc (both_routes r l).1 .discard DFrac.valid_discard with ⟨%γ, H⟩
  imod savedProp_alloc (D := taskInterp r) (storable_of_fits (fits_package P hP t)) .discard
    DFrac.valid_discard with ⟨%γ', H'⟩
  imodintro
  iexists γ, γ'
  iframe H H'

/-! ## A client one rank up -/

instance hasRank_package (P : WProp B) [hP : HasRank P (Rank.succ r)] (t : Val) :
    HasRank (package r P t) (Rank.succ r) :=
  ⟨fits_package P hP.fits t⟩

variable (r) in
/-- The invariant of the client: the package, natively, at the rank `Rank.succ r`. -/
abbrev outer (P : WProp B) [HasRank P (Rank.succ r)] (t : Val) : WProp B :=
  invP ⊤ (package r P t)

variable (P : WProp B) [HasRank P (Rank.succ r)] (t : Val) [RankIn (Rank.succ r) β]

theorem outer_alloc {E : NSet Name} :
    package r P t ⊢ fupd β (dec (taskInterp r)) E E (outer r P t) :=
  invP_alloc ⊤

/-- The task kept in the invariant, known under `.rank (Rank.succ r)`, runs under a larger bound. -/
theorem outer_run :
    outer r P t ⊢ pwp β (dec (taskInterp r)) ∅ ⊥ ⊤ hl(&t #())
      (fun _ => iprop(True)) := by
  iintro #H
  iapply fupd_gwp
  imod invP_acc (NSet.subset_univ _) $$ H with ⟨⟨HP, #HT⟩, Hclose⟩
  imod Hclose $$ [HP]
  · unfold package
    iframe HP HT
  imodintro
  ihave Hrun := isTask_pwp $$ HT
  iapply gwp_mono_bound $$ Hrun

end Tests.ProgramLogic.Knowledge.Callback
end NoStepIndex

end
