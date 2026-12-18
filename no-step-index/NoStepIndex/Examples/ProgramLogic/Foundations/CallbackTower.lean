module

public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.Ghost.Saved
public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.ProgramLogic.Combined.AtRank
public import NoStepIndex.Examples.ProgramLogic.Foundations.Callback

/-! # The callback in the tower

The callback of `Examples/ProgramLogic/Foundations/Callback.lean` in the tower of worlds, where
stratification meets consistent knowledge (`docs/two-foundations.md` §4). The layout of rank `r`
registers the invariants of the heap cells at the rank `r`, with every name as their namespace.
Its decoder reads the knowledge itself at the label of a heap cell of every rank; at a knowledge
that fits at `b` it fits below `b` (`worldInterp_decBelow`). The tasks are stored in the
invariants of rank `r`, so they fit at `Rank.succ r` (`tasks_atRank`) and the domain is the bound
`.rank (Rank.succ r)`: the one rank that the layout names. Against the flat layout
(`Examples/ProgramLogic/Foundations/CallbackFlat.lean`) the namespace and the masks are the same,
every name and the full mask; the domain and the ranks of the labels differ. The layout realizes
the interface by definition (`realizes`), and the program is safe by the proof of the interface
(`demo_safe`).

What the tower adds: the labels are the heap cells beside the native labels
(`WithNative CellU`), so the body of a heap cell at what is known is stored both as the
interpretation of its label at rank `r` and natively one rank up (`both_routes`). A client chooses
a private proposition `P` that fits at `Rank.succ r` after the tasks are fixed, keeps it next to a
task in a native invariant one rank up (`outer_alloc`) and runs the task from it (`outer_run`),
under every bound that contains the rank of that invariant: no label is added for `P`, and no
equation of the callback is solved again. Everything but `demo_safe` holds at any rank order and
any base with a heap.

Main statements: `tasks_atRank`, `realizes`, `demo_safe`, `both_routes`, `outer_run`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Foundations.CallbackTower
open Foundations.Callback Iris.Std.LawfulSet
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation Ordinals

universe u

/-- The labels of the heap cells: the locations, at every rank. -/
abbrev CellU : Type u → Type u := fun _ => ULift Loc

/-- The ghost state: invariants and saved propositions whose labels are the heap cells and the
native labels. -/
abbrev CellGF : Type u → Type u :=
  GProd (Over (WithNative CellU) RegF) (GNamed (Over (WithNative CellU) SavedF))

/-- The propositions: the tower at the ranks `I`, over the base `B`, with the ghost state
`CellGF`. -/
abbrev WProp (I : Type u) [Rank I] (B : Type) [UCMRA B] : Type u := IProp I B CellGF

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The interpretation of the heap cells at the knowledge `G`: the label `x` of every rank is the
body of the heap cell `x` at `G`. -/
abbrev cellInterp (G : Val → WProp I B) (s : I) (x : LabelAt B CellGF CellU s) : WProp I B :=
  Layout.body G x.down

/-- The interpretation of the world at the knowledge `G`: `cellInterp G` on the cells, the lift on
the native labels. -/
abbrev worldInterp (G : Val → WProp I B) :
    (s : I) → LabelAt B CellGF (WithNative CellU) s → WProp I B :=
  WithNative.extend (cellInterp G)

theorem worldInterp_decBelow {G : Val → WProp I B} {b : I} (hG : FitsAll b G) :
    DecBelow (dec (worldInterp G)) b :=
  DecBelow.extend_of_fits fun _ _ _ =>
    Fits.exists fun t => (fits_pointsTo _ _ _).sep (hG t).intuitionistically

variable (r : I)

/-- The layout of rank `r`: the domain is the bound `.rank (Rank.succ r)` of the tasks, the
namespace every name, the label of the heap cell `l` the label `.inr ⟨l⟩` of rank `r`, and the
decoder at `G` is `worldInterp G`. -/
abbrev cells : Layout (WProp I B) (IName I) Name (Label I B CellGF (WithNative CellU)) where
  domain := below (.rank (Rank.succ r))
  nspace := NSet.univ
  label l := ⟨r, .inr ⟨l⟩⟩
  dec G := dec (worldInterp G)

/-- The claims are at the rank `Rank.succ r`: world satisfaction over the cells of rank below
`Rank.succ r` at the decoder of a knowledge that fits there fits (`fits_wsat`). -/
theorem tasks_atRank : (cells (B := B) r).tasks.AtRank (Rank.succ r) where
  fits_wsat _ hG := haveI := worldInterp_decBelow hG; fits_wsat
  fits_post _ _ _ _ := fits_true _
  fits_stateInterp σ := fits_heapInterp _ (heapOf σ)
  fits_forkPost _ := fits_true _

/-- The layout realizes the interface: the bound `.rank (Rank.succ r)` contains the rank `r` of the
labels of the heap cells (`RankIn`, by instance search), so it has room for their invariants, and
the decoder at the label of a heap cell is its body, by definition. -/
theorem realizes : (cells (B := B) r).Realizes where
  mem_domain _ _ hk := RankIn.mem_of_eq (β := .rank (Rank.succ r)) hk
  fresh l := fresh_cell (U := WithNative CellU) (β := .rank (Rank.succ r)) NSet.predInfinite_univ
    (.inr ⟨l⟩)
  read _ _ _ := rfl

/-- From the empty heap no thread of `demo` gets stuck, at the ordinals, the layout of rank `0` and
the base `HeapBase Unit`, by the proof of the interface (`Realizes.demo_closed`). -/
theorem demo_safe : Adequate demo default (fun _ => True) :=
  pwp_adequacy_heap (realizes (B := HeapBase Unit) (0 : Ordinal.{0})).demo_closed

/-! ## What the tower adds -/

/-- The interpretation of the development: the heap cells hold tasks. -/
abbrev taskInterp : (s : I) → LabelAt B CellGF (WithNative CellU) s → WProp I B :=
  worldInterp (cells r).isTask

/-- Two routes: the body of the heap cell `l` at what is known is the interpretation of the label
`.inr ⟨l⟩` of rank `r`, and it fits at `Rank.succ r` (`storable_and_fits_known`), where the native
labels store what fits (`storable_of_fits`). -/
theorem both_routes (l : Loc) :
    Storable (taskInterp (B := B) r) r (Layout.body (cells r).isTask l) ∧
      Fits (Rank.succ r) (Layout.body (cells (B := B) r).isTask l) :=
  storable_and_fits_known (V := (cells r).tasks.valid (cells r).domain ∅) (r := r) worldInterp
    (.inr ⟨l⟩) (fun G => Layout.body G l) (fun _ h => (tasks_atRank r).fits_valid h)
    (fun _ _ => rfl) fun _ h =>
      Fits.exists fun t => (fits_pointsTo _ _ _).sep (h t).intuitionistically

/-- The package of a client: a private proposition `P` next to the task `t`. -/
abbrev package (P : WProp I B) (t : Val) : WProp I B := iprop(P ∗ □ (cells r).isTask t)

theorem fits_package (P : WProp I B) (hP : Fits (Rank.succ r) P) (t : Val) :
    Fits (Rank.succ r) (package r P t) :=
  hP.sep (((tasks_atRank r).fits_known t).intuitionistically)

theorem save_both (l : Loc) (t : Val) (P : WProp I B) (hP : Fits (Rank.succ r) P) :
    ⊢ |==> ∃ γ γ', savedProp (taskInterp r) r γ (Layout.body (cells r).isTask l) ∗
      savedProp (taskInterp r) (Rank.succ r) γ' (package r P t) := by
  imod savedProp_alloc (both_routes r l).1 with ⟨%γ, H⟩
  imod savedProp_alloc (D := taskInterp r) (storable_of_fits (fits_package r P hP t)) with ⟨%γ', H'⟩
  imodintro
  iexists γ, γ'
  iframe H H'

/-! ## A client one rank up -/

/-- The package has the rank `Rank.succ r` when `P` has it (`fits_package`). -/
instance hasRank_package (P : WProp I B) [hP : HasRank P (Rank.succ r)] (t : Val) :
    HasRank (package r P t) (Rank.succ r) :=
  ⟨fits_package r P hP.fits t⟩

/-- The invariant of the client: the package, natively, at the rank `Rank.succ r`. -/
abbrev outer (P : WProp I B) [HasRank P (Rank.succ r)] (t : Val) : WProp I B :=
  invP NSet.univ (package r P t)

variable (P : WProp I B) [HasRank P (Rank.succ r)] (t : Val) {β : Bound I}
  [RankIn (Rank.succ r) β]

/-- The invariant of the client is allocated under every bound that contains its rank. -/
theorem outer_alloc {E : NSet Name} :
    package r P t ⊢ fupd (below β) (dec (taskInterp r)) E E (outer r P t) :=
  invP_alloc NSet.predInfinite_univ

/-- Run the task of the client, under every bound that contains the rank of its invariant: open
the invariant, keep the task, close the invariant, and run the task, which is known under the
bound `.rank (Rank.succ r)`, under the larger bound (`gwp_mono_bound`). -/
theorem outer_run :
    outer r P t ⊢ pwp (below β) (dec (taskInterp r)) ∅ ⊥ NSet.univ hl(v(&t) #())
      (fun _ => iprop(True)) := by
  iintro #H
  iapply fupd_gwp
  imod invP_acc (NSet.subset_univ _) $$ H with ⟨⟨HP, #HT⟩, Hclose⟩
  imod Hclose $$ [HP]
  · unfold package
    iframe HP HT
  imodintro
  ihave Hrun := Layout.isTask_closed $$ HT
  iapply gwp_mono_bound $$ Hrun

end Foundations.CallbackTower
end NoStepIndex

end
