module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.Ghost.Saved
public import NoStepIndex.ProgramLogic.Knowledge.AtRank

/-! # A callback that stores itself in an invariant of the tower

A callback that stores itself in a heap cell and runs the previous occupant, by consistent
knowledge (`docs/two-foundations.md` §4, `docs/consistent-knowledge.md` §2.3). The heap cell `l`
is under the invariant of the label `.inr ⟨l⟩` of rank `r` (`handle`), whose interpretation at the
knowledge `G` is the body of the heap cell, `∃ t, l ↦ t ∗ □ G t`, by definition. The claims
"`t #()` is safe" are at the full mask; a task is a claim that is known under the bound
`.rank (Rank.succ r)` (`isTask`), the one bound at a rank that the example names, because the
tasks are stored in the invariants of rank `r`, and they fit there (`tasks_atRank`). The handle is
opened and allocated, and a task runs, under every bound that contains the rank `r` (`RankIn r β`,
found by instance search; `isTask_run`, by `gwp_mono_bound`).

`exchange l` is a task (`exchange_isTask`) by coinduction for one claim, against an arbitrary
generated knowledge `G`: open the handle, exchange, close the invariant with the claim being
proved, and run the claim of the previous occupant through the licence of `G`. The proof never
learns what the previous occupant is. `demo` calls the callback, which runs `skip`, and then the
occupant, which is the callback again and loops: its weakest precondition, under the top, is one
of safety, not of termination (`demo_safe`).

The labels are the heap cells beside the native labels (`WithNative CellU`), so the body of a heap
cell at what is known is stored both as the interpretation of its label at rank `r` and natively
one rank up (`both_routes`). A client chooses a private proposition `P` that fits at
`Rank.succ r` after the tasks are fixed, keeps it next to a task in a native invariant one rank up
(`outer_alloc`) and runs the task from it (`outer_run`), under every bound that contains the rank
of that invariant: no label is added for `P`, and no equation of the callback is solved again.
Everything but `demo_safe` holds at any rank order and any base with a heap.

Main statements: `exchange_isTask`, `demo_safe`, `both_routes`, `outer_run`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Knowledge.Callback
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation Ordinals

universe u

/-! ## The programs -/

/-- The callback of the heap cell `l`: it puts itself in the cell and calls the previous
occupant. -/
def exchange (l : Loc) : Val := hl_val(rec self _ := xchg(#l, self) #())

/-- The callback that does nothing. -/
def skip : Val := hl_val(λ _, #())

/-- Allocate a heap cell holding `skip`, call the callback of the heap cell once, then call the
occupant of the heap cell. -/
def demo : Exp :=
  hl(let l := ref(v(&skip)); (rec self _ := xchg(l, self) #()) #(); (!l) #())

/-! ## The setting: heap cells holding tasks -/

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

/-- The body of the heap cell `l` at the knowledge `G`: it holds a value `t` and the persistent
claim `G t`. -/
abbrev body (G : Val → WProp I B) (l : Loc) : WProp I B := iprop(∃ t : Val, l ↦ t ∗ □ G t)

/-- The interpretation of the heap cells at the knowledge `G`: the label `x` of every rank is the
body of the heap cell `x` at `G`. -/
abbrev cellInterp (G : Val → WProp I B) (s : I) (x : LabelAt B CellGF CellU s) : WProp I B :=
  body G x.down

/-- The interpretation of the world at the knowledge `G`: `cellInterp G` on the heap cells, the
lift on the native labels. -/
abbrev worldInterp (G : Val → WProp I B) :
    (s : I) → LabelAt B CellGF (WithNative CellU) s → WProp I B :=
  WithNative.extend (cellInterp G)

theorem worldInterp_decBelow {G : Val → WProp I B} {b : I} (hG : FitsAll b G) :
    DecBelow (dec (worldInterp G)) b :=
  DecBelow.extend_of_fits fun _ _ _ =>
    Fits.exists fun t => (fits_pointsTo _ _ _).sep (hG t).intuitionistically

/-- The claims: a claim is a value `t`, about the call `t #()` at the full mask, with the
postcondition `True`. (An `abbrev`, so that the proof mode sees the projections.) -/
abbrev tasks : Claims I B CellGF (WithNative CellU) Exp Val Val where
  dec G := dec (worldInterp G)
  mask _ := NSet.univ
  expr t := hl(v(&t) #())
  post _ _ _ := iprop(True)

/-- The claims are at every rank `b`: under the bound `.rank b`, world satisfaction at a knowledge
that fits at `b` fits at `b` (`fits_wsat`). -/
theorem tasks_atRank (b : I) : (tasks (I := I) (B := B)).AtRank b where
  fits_wsat _ hG := haveI := worldInterp_decBelow hG; fits_wsat
  fits_post _ _ _ _ := fits_true _
  fits_stateInterp σ := fits_heapInterp _ (heapOf σ)
  fits_forkPost _ := fits_true _

/-- `t` is a task of the rank `r`: a claim that is known under the bound `.rank (Rank.succ r)`,
with no ambient call specification. -/
def isTask (r : I) : Val → WProp I B := tasks.known (.rank (Rank.succ r)) ∅

/-- The interpretation of the development: the heap cells hold tasks. -/
abbrev taskInterp (r : I) : (s : I) → LabelAt B CellGF (WithNative CellU) s → WProp I B :=
  worldInterp (isTask r)

/-- The handle of the heap cell `l`: the invariant of the label `.inr ⟨l⟩` of rank `r`, with every
name as its namespace. -/
abbrev handle (r : I) (l : Loc) : WProp I B := invAt NSet.univ r (.inr ⟨l⟩)

variable {r : I} {l : Loc} {t : Val} {β : Bound I}

/-- The handle is opened under every bound that contains its rank, at every knowledge: the
interpretation of its label is the body of the heap cell. -/
theorem handle_acc [RankIn r β] {G : Val → WProp I B} :
    handle r l ⊢ fupd β (dec (worldInterp G)) NSet.univ (NSet.univ \ NSet.univ)
      iprop(body G l ∗
        (body G l -∗ fupd β (dec (worldInterp G)) (NSet.univ \ NSet.univ) NSet.univ emp)) :=
  invAt_acc (D := worldInterp G) (.inr ⟨l⟩) subset_refl

/-- The handle is allocated under every bound that contains its rank, from the body of the heap
cell. -/
theorem handle_alloc [RankIn r β] {G : Val → WProp I B} {E : NSet Name} :
    body G l ⊢ fupd β (dec (worldInterp G)) E E (handle r l) :=
  invAt_alloc (D := worldInterp G) (.inr ⟨l⟩) NSet.predInfinite_univ

/-- A task runs under the bound of what is known: it is the weakest precondition of its claim
(`Claims.known_plain`). -/
theorem isTask_pwp :
    isTask (B := B) r t ⊢ pwp (.rank (Rank.succ r)) (dec (taskInterp r)) ∅ ⊥ NSet.univ hl(v(&t) #())
      (fun _ => iprop(True)) :=
  Claims.known_plain

/-- A task runs under every bound that contains the rank `r` (`gwp_mono_bound`). -/
theorem isTask_run [RankIn r β] :
    isTask (B := B) r t ⊢ pwp β (dec (taskInterp r)) ∅ ⊥ NSet.univ hl(v(&t) #())
      (fun _ => iprop(True)) :=
  isTask_pwp.trans gwp_mono_bound

/-- Run the occupant of the heap cell, under every bound that contains the rank of its handle. -/
theorem run_cell [RankIn r β] :
    handle (B := B) r l ⊢ pwp β (dec (taskInterp r)) ∅ ⊥ NSet.univ hl((!#l) #())
      (fun _ => iprop(True)) := by
  iintro #H
  hl_bind
  imod handle_acc (G := isTask r) $$ H with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists v
    iframe Hl Hv
  imodintro
  iapply isTask_run $$ Hv

/-- The callback is a task, from the handle of its heap cell, by coinduction for one claim: the
invariant is closed with the claim being proved, and the previous occupant, which may be the same
callback, runs through the licence of the same arbitrary generated knowledge. -/
theorem exchange_isTask : handle (B := B) r l ⊢ isTask r (exchange l) := by
  refine tasks.known_cofix_pure_step (e' := hl(xchg(#l, v(&(exchange l))) #()))
    purePrimStep_beta fun G _ hself => ?_
  iintro #H
  hl_bind
  imod handle_acc (G := G) $$ H with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_xchg $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists exchange l
    iframe Hl
    imodintro
    iapply hself $$ H
  imodintro
  iapply tasks.gwp_run_post (c := v) CallSpec.le_union_left subset_refl rfl $$ Hv

theorem skip_isTask : ⊢ isTask (B := B) r skip :=
  tasks.known_intro_pure_step
    purePrimStep_beta
    fun _ _ => true_intro.trans (gwp_value (Φ := fun _ => iprop(True)))

/-- The program is safe, under the top, with the heap cell at any rank `r`. -/
theorem demo_pwp :
    ⊢ pwp ⊤ (dec (taskInterp (B := B) r)) ∅ ⊥ NSet.univ demo (fun _ => iprop(True)) := by
  unfold demo
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pure
  hl_pure
  imod handle_alloc (r := r) (G := isTask r) $$ [Hl] with #H
  · iexists skip
    iframe Hl
    imodintro
    iapply skip_isTask
  iapply pwp_seq
  hl_pure
  rw [show hl_val(rec self _ := xchg(#l, self) #()) = exchange l from rfl]
  iapply gwp_wand
  isplitl []
  · iapply (exchange_isTask.trans isTask_run) $$ H
  iintro %v -
  iapply run_cell $$ H

/-- From the empty heap no thread of `demo` gets stuck, at the ordinals, the heap cell at the rank
`0` and the base `HeapBase Unit`. -/
theorem demo_safe : Adequate demo default (fun _ => True) :=
  pwp_adequacy_heap (demo_pwp (B := HeapBase Unit) (r := (0 : Ordinal.{0})))

/-! ## Two routes of storage -/

/-- Two routes: the body of the heap cell `l` at what is known is the interpretation of the label
`.inr ⟨l⟩` of rank `r`, and it fits at `Rank.succ r` (`storable_and_fits_known`), where the native
labels store what fits (`storable_of_fits`). -/
theorem both_routes (r : I) (l : Loc) :
    Storable (taskInterp (B := B) r) r (body (isTask r) l) ∧
      Fits (Rank.succ r) (body (isTask (B := B) r) l) :=
  storable_and_fits_known (V := tasks.valid (.rank (Rank.succ r)) ∅) (r := r) worldInterp
    (.inr ⟨l⟩) (fun G => body G l) (fun _ h => (tasks_atRank (Rank.succ r)).fits_valid h)
    (fun _ _ => rfl) fun _ h =>
      Fits.exists fun t => (fits_pointsTo _ _ _).sep (h t).intuitionistically

variable (r) in
/-- The package of a client: a private proposition `P` next to the task `t`. -/
abbrev package (P : WProp I B) (t : Val) : WProp I B := iprop(P ∗ □ isTask r t)

theorem fits_package (P : WProp I B) (hP : Fits (Rank.succ r) P) (t : Val) :
    Fits (Rank.succ r) (package r P t) :=
  hP.sep (((tasks_atRank (Rank.succ r)).fits_known t).intuitionistically)

theorem save_both (l : Loc) (t : Val) (P : WProp I B) (hP : Fits (Rank.succ r) P) :
    ⊢ |==> ∃ γ γ', savedProp (taskInterp r) r γ (body (isTask r) l) ∗
      savedProp (taskInterp r) (Rank.succ r) γ' (package r P t) := by
  imod savedProp_alloc (both_routes r l).1 with ⟨%γ, H⟩
  imod savedProp_alloc (D := taskInterp r) (storable_of_fits (fits_package P hP t)) with ⟨%γ', H'⟩
  imodintro
  iexists γ, γ'
  iframe H H'

/-! ## A client one rank up -/

/-- The package has the rank `Rank.succ r` when `P` has it (`fits_package`). -/
instance hasRank_package (P : WProp I B) [hP : HasRank P (Rank.succ r)] (t : Val) :
    HasRank (package r P t) (Rank.succ r) :=
  ⟨fits_package P hP.fits t⟩

variable (r) in
/-- The invariant of the client: the package, natively, at the rank `Rank.succ r`. -/
abbrev outer (P : WProp I B) [HasRank P (Rank.succ r)] (t : Val) : WProp I B :=
  invP NSet.univ (package r P t)

variable (P : WProp I B) [HasRank P (Rank.succ r)] (t : Val) [RankIn (Rank.succ r) β]

/-- The invariant of the client is allocated under every bound that contains its rank. -/
theorem outer_alloc {E : NSet Name} :
    package r P t ⊢ fupd β (dec (taskInterp r)) E E (outer r P t) :=
  invP_alloc NSet.predInfinite_univ

/-- Run the task of the client, under every bound that contains the rank of its invariant: open
the invariant, keep the task, close the invariant, and run the task, which is known under the
bound `.rank (Rank.succ r)`, under the larger bound (`gwp_mono_bound`). -/
theorem outer_run :
    outer r P t ⊢ pwp β (dec (taskInterp r)) ∅ ⊥ NSet.univ hl(v(&t) #())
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

end Knowledge.Callback
end NoStepIndex

end
