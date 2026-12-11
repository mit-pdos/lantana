import NoStepIndex.Examples.Claims.StoredTask

/-! # A terminating task stored in the invariant it opens

The total-correctness counterpart of `NoStepIndex/Examples/Claims/StoredTask.lean`: claims of
total correctness (`NoStepIndex/Program/Total/Claims.lean`; at a level of the tower, the section
"Total correctness" of `NoStepIndex/Tower/Claims.lean`), on HeapLang, with the total weakest
precondition `twp`.

**Setting.** As in `StoredTask` (whose labels `CellLabel`, base `TBase`, label functor `TU`,
propositions `TProp`, handle `cellInv` and the values `skipV` and `storeSelfV` are reused), a
shared cell `l` is protected by the invariant `cellInv N r l` of the application label `cell l`
at a rank `r`. A claim is now a pair `(t, n)` of a value and a *measure*: the call `t #()`
terminates and runs only stored claims of measure below `n` (`taskLt`, well founded:
`taskLt_wf`). The cell holds tasks of measure `0`: the decoder at a knowledge `G` is
`cellDecT G`, `∃ t, l ↦ t ∗ □ floor (Rank.succ r) (G (t, 0))`, stratified at every knowledge.

* `tasksT b` is the family of claims of the level `b` (`tasksT_atLevel`). The knowledge of the
  development is what is known of total correctness at the level `Rank.succ r`, `taskKnow r`
  (`Claims.tknownAt`), and `isTaskT r n t` is its claim `(t, n)` (`taskKnow_eq`: the knowledge
  is `fun c => isTaskT r c.2 c.1`).
* It fits at `Rank.succ r` (`fits_isTaskT`), so the floor leaves the decoder of the development
  `taskDecT r` (`cellDecT_taskKnow`); and since the order is well founded, a task is a closed
  total weakest precondition at that decoder, at the level `Rank.succ r` (`isTaskT_twp`).
* A proof that a value is a task is parametric in the global knowledge `G` (`Claims.TGlobalAt`;
  `isTaskT_intro`, and `Claims.tknownAt_coind`): a total weakest precondition over the decoder
  `cellDecT G`, under the hypothesis that the claims of `G` below it run (`Claims.RunsBelow`). A
  stored task of measure `0` read from the cell is run by that hypothesis, by a task of measure
  at least `1` (`twp_run_cell`).

**The measure constrains which stored code a task runs, not which invariants it opens.** The
decoder `cellDecT G` is the same for all claims, so a task of measure `0` opens the invariant of
the cell that stores it and overwrites the cell, with itself (`storeSelf_isTaskT`), and
terminates. The runner `runCellV l` runs whatever task the cell holds; it has measure `1`
(`runCell_isTaskT`) and so cannot be stored in the cell, which holds tasks of measure `0`. With
no measure the runner stored in the cell would be Landin's knot (`StoredTask.knot_isTask`), which
diverges. No step-index and no later modality appear anywhere.

| Statement | Here |
|---|---|
| the order of the claims, by measure, is well founded | `taskLt`, `taskLt_wf` |
| a task fits at `Rank.succ r`: it is stored in a label of rank `r` | `fits_isTaskT` |
| the decoder equation at rank `r` (the floor disappears) | `cellDecT_taskKnow` |
| a task is a closed total weakest precondition at the level `Rank.succ r` | `isTaskT_twp` |
| introduction, parametric in the knowledge, with the claims below runnable | `isTaskT_intro` |
| a task of measure `n` is one of every measure `m ≥ n` | `isTaskT_mono` |
| `λ _, #()` is a task of every measure | `skip_isTaskT` |
| run the content of the cell, at a knowledge whose claims of measure `0` run | `twp_run_cell` |
| store a task of measure `0` into the cell | `twp_store_task` |
| the self-storing task opens and updates its own invariant: measure `0` | `storeSelf_isTaskT` |
| the runner `λ _, (!#l) #()` runs what the cell holds: measure `1` | `runCell_isTaskT` |
| store, run the runner, run the cell; terminates from the empty heap | `mainT_twp`, `mainT_total` |

* `storeSelf_isTaskT`: by coinduction on the knowledge (`Claims.tknownAt_coind`, with the family
  `⌜c = (storeSelfV l, 0)⌝ ∗ cellInv N r l`): after its β-step the task opens the invariant and
  stores itself; the claim `G (storeSelfV l, 0)` that closes the invariant comes from the family,
  persistent because the handle is, and its own floor because `G` fits (`Claims.TGlobalAt.fits`).
  The coinduction is on the knowledge, not on the program: the task runs no claim.
* `runCell_isTaskT`: after its β-step the runner loads the cell under the invariant, keeps the
  persistent `□ floor (Rank.succ r) (G (t, 0))`, closes the invariant, and runs `t #()` by the
  hypothesis `RunsBelow` at `(t, 0)`, since `0 < 1`.
* `mainT_twp`: allocate the cell holding `skipV` and its invariant, store the self-storing task,
  call the runner (which runs the self-storing task, which stores itself again), then run the
  cell's content directly (`twp_run_cell` at the knowledge of the development, whose claims run:
  `isTaskT_twp`). `mainT_total` is the closed statement at `I := Nat`, `r := 0`, by
  `twp_total_heap` over the cut at `1`: the run from the empty heap terminates.

## What was awkward

* *The call of the runner is reached by three single pure steps.* `hl_pures` would also take the
  β-step of `(λ _, (!#l) #()) #()`, past the point where the call is the claim of the runner. Three
  `hl_pure` steps stop at the call of the closure value, which `rw [← runCellV_def]` folds; then
  `twp_seq` and `twp_wand` with `isTaskT_twp`. A tactic "pure steps up to the call of a closure
  value" would make this robust.
* *The family of claims is an `abbrev`.* With `def tasksT`, `hl_rec` fails in `storeSelf_isTaskT`:
  the goal that `Claims.tknownAt_coind` produces has the expression `(tasksT _).expr c`, which the
  tactic does not unfold to the call.
* *The knowledge is indexed by pairs.* `fun c => isTaskT r c.2 c.1` is the knowledge
  `(tasksT _).tknownAt _ taskLt` only up to η for pairs (`taskKnow_eq`, `rfl`); the decoder is
  stated at `taskKnow r`, the knowledge itself, so that `Claims.AtLevel.tknownAt_twp` applies with
  no conversion.
* *One claim by coinduction.* `storeSelf_isTaskT` proves one claim that uses itself through
  `Claims.tknownAt_coind` with the family `⌜c = (storeSelfV l, 0)⌝ ∗ cellInv N r l`, and first
  rewrites the handle into that family.
* The order is called `taskLt`, not `lt`, so as not to shadow `LT.lt` in the namespace.
* Nothing was missing from the tactics: `hl_bind`, `hl_rec`, `hl_pure`, `hl_pures` and `hl_value`
  work on `twp` goals, and `imod` opens an invariant around an atomic expression in a `twp` goal
  (`elimModal_fupd_twp_atomic`). -/

noncomputable section

namespace NoStepIndex
namespace StoredTaskTotal
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open StoredTask (CellLabel TBase TU TProp cellInv skipV storeSelfV storeSelfV_def)

/-! ## The order of the claims -/

/-- The order of the claims: by their measure. -/
def taskLt (c c' : Val × Nat) : Prop := c.2 < c'.2

/-- The order of the claims is well founded. -/
theorem taskLt_wf : WellFounded taskLt := (measure (Prod.snd : Val × Nat → Nat)).wf

/-! ## The setting: cells holding claims of measure `0` -/

variable {I : Type} [Rank I]

/-- The decoder at the knowledge `G`: the cell `l` holds a value `t` together with a persistent
claim `(t, 0)`, a task of measure `0`, floored at the successor of the rank of the label. (An
`abbrev`, so that the proof mode sees the existential.) -/
abbrev cellDecT (G : Val × Nat → TProp I) : (r : I) → TU (Carrier TBase TU r) → TProp I
  | r, .cell l => iprop(∃ t : Val, l ↦ t ∗ □ floor (Rank.succ r) (G (t, 0)))

/-- The decoder is stratified at every knowledge: the floor fits. -/
instance cellDecT_stratified (G : Val × Nat → TProp I) : Stratified (cellDecT G) where
  fits r u := by
    cases u with
    | cell l => exact Fits.exists fun _ => (fits_pointsTo _ _ _).sep fits_floor.intuitionistically

variable {N : Name → Prop} {r : I} {l : Loc} {t : Val} {n : Nat}

/-- Allocation of the invariant of the cell `l` from its body, at the decoder of a knowledge. -/
theorem cellInv_alloc {G : Val × Nat → TProp I} {S E : NSet (IName I)} (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace r N) S) :
    cellDecT G r (.cell l) ⊢ fupd S (dec (cellDecT G)) E E (cellInv N r l) :=
  invU_alloc (U := TU) (D := cellDecT G) (CellLabel.cell l) hN hNS

/-- The accessor of the invariant of the cell `l`, at the decoder of a knowledge. -/
theorem cellInv_acc {G : Val × Nat → TProp I} {S E : NSet (IName I)}
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    cellInv N r l ⊢ fupd S (dec (cellDecT G)) E (NSet.diff E (nspace r N))
      iprop(cellDecT G r (.cell l) ∗
        (cellDecT G r (.cell l) -∗ fupd S (dec (cellDecT G)) (NSet.diff E (nspace r N)) E emp)) :=
  invU_acc (U := TU) (D := cellDecT G) (CellLabel.cell l) hS hE

/-! ## Tasks of total correctness -/

/-- The claims of the level `b`: a claim is a value `t` with a measure; it is about the call
`t #()` at the mask `cut b`, with the postcondition `True`. (An `abbrev`, so that the proof mode
sees the projections.) -/
abbrev tasksT (b : I) : Claims (TProp I) (IName I) (Label I TBase TU) Exp Val (Val × Nat) where
  dec G := dec (cellDecT G)
  mask _ := cut b
  expr c := hl(v(&c.1) #())
  post _ _ _ := iprop(True)

/-- The claims of the level `b` are at the level `b`. -/
theorem tasksT_atLevel (b : I) : (tasksT b).AtLevel b where
  wsat _ _ := fits_wsat
  mask _ := NSet.Subset.refl _
  post _ _ _ _ := fits_true b
  state σ := fits_heapInterp b (heapOf σ)
  fork _ := fits_true b

/-- The knowledge of the development: what is known of total correctness at the level
`Rank.succ r`, for the order by measure. -/
def taskKnow (r : I) : Val × Nat → TProp I :=
  (tasksT (Rank.succ r)).tknownAt (Rank.succ r) taskLt

/-- `t` is a task of the rank `r` and of the measure `n`: the claim `(t, n)` of the knowledge of
the development. -/
def isTaskT (r : I) (n : Nat) (t : Val) : TProp I := taskKnow r (t, n)

/-- The knowledge of the development, as tasks. -/
theorem taskKnow_eq : taskKnow r = fun c => isTaskT r c.2 c.1 := rfl

/-- The decoder of the development: the cells hold tasks of measure `0`. -/
abbrev taskDecT (r : I) : Label I TBase TU → TProp I := dec (cellDecT (taskKnow r))

/-- A task of the rank `r` fits at `Rank.succ r`: it is stored at the rank `r`, as the body of an
application label. -/
theorem fits_isTaskT : Fits (Rank.succ r) (isTaskT r n t) :=
  (tasksT_atLevel (Rank.succ r)).fits_tknownAt (t, n)

/-- **The decoder equation** at the rank `r`: the cell holds a value and the persistent claim
that it is a task of measure `0`. -/
theorem cellDecT_taskKnow :
    cellDecT (taskKnow r) r (.cell l) ⊣⊢ iprop(∃ t, l ↦ t ∗ □ isTaskT r 0 t) := by
  show iprop(∃ t, l ↦ t ∗ □ floor (Rank.succ r) (isTaskT r 0 t)) ⊣⊢ _
  simp only [floor_of_fits fits_isTaskT]
  exact .rfl

/-- **Use.** A task is a closed total weakest precondition for its call, at the decoder of the
development, at the level `Rank.succ r`: the order by measure is well founded. -/
theorem isTaskT_twp :
    isTaskT r n t ⊢ twp (cut (Rank.succ r)) (taskDecT r) (cut (Rank.succ r)) hl(v(&t) #())
      (fun _ => iprop(True)) :=
  (tasksT_atLevel (Rank.succ r)).tknownAt_twp taskLt_wf (t, n)

/-- **Introduction.** `t` is a task of the measure `n` if, at every global knowledge `G` of the
level `Rank.succ r` that runs its claims below `n`, the call `t #()` has a total weakest
precondition over the decoder at `G`. -/
theorem isTaskT_intro {P : TProp I}
    (h : ∀ G, (tasksT (Rank.succ r)).TGlobalAt (Rank.succ r) taskLt G →
      (tasksT (Rank.succ r)).RunsBelow taskLt (cut (Rank.succ r)) G (t, n) →
      P ⊢ twp (cut (Rank.succ r)) (dec (cellDecT G)) (cut (Rank.succ r)) hl(v(&t) #())
        (fun _ => iprop(True))) :
    P ⊢ isTaskT r n t :=
  Claims.tknownAt_intro (c := (t, n)) h

/-- A task of the measure `n` is a task of every larger measure: it runs fewer claims than it
may (`Claims.TGlobalAt.tknownAt_twp`). -/
theorem isTaskT_mono {m : Nat} (h : n ≤ m) : isTaskT r n t ⊢ isTaskT r m t :=
  isTaskT_intro fun _ hG hrun =>
    hG.tknownAt_twp fun c' hc' => hrun c' (Nat.lt_of_lt_of_le hc' h)

/-! ## Running and storing the content of the cell -/

/-- **Running the content of the cell**, at the decoder of a knowledge `G` whose claims of
measure `0` run: load the value `t` under the invariant, keep the persistent
`□ floor (Rank.succ r) (G (t, 0))`, close the invariant, and run `t #()`. -/
theorem twp_run_cell {G : Val × Nat → TProp I}
    (hrun : ∀ t, G (t, 0) ⊢ twp (cut (Rank.succ r)) (dec (cellDecT G)) (cut (Rank.succ r))
      hl(v(&t) #()) (fun _ => iprop(True))) :
    cellInv N r l ⊢ twp (cut (Rank.succ r)) (dec (cellDecT G)) (cut (Rank.succ r))
      hl((!#l) #()) (fun _ => iprop(True)) := by
  iintro #Hinv
  hl_bind
  imod cellInv_acc (G := G) (nspace_subset_cut (Rank.lt_succ r))
    (nspace_subset_cut (Rank.lt_succ r)) $$ Hinv with ⟨⟨%t, Hl, #Ht⟩, Hclose⟩
  iapply twp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists t
    isplitl [Hl]
    · iexact Hl
    · iexact Ht
  imodintro
  iapply hrun
  iapply floor_elim
  iexact Ht

/-- Allocation of the invariant of a cell holding a task of measure `0`, at the decoder of the
development. -/
theorem cellInv_alloc_task {w : Val} {E : NSet (IName I)} (hN : NSet.Infinite N) :
    iprop(l ↦ w ∗ □ isTaskT r 0 w) ⊢ fupd (cut (Rank.succ r)) (taskDecT r) E E (cellInv N r l) :=
  (exists_intro (Ψ := fun t => iprop(l ↦ t ∗ □ isTaskT r 0 t)) w).trans <|
    cellDecT_taskKnow.2.trans (cellInv_alloc hN (nspace_subset_cut (Rank.lt_succ r)))

/-- **Storing a task** of measure `0` into the cell, at the decoder of the development: open the
invariant around the store, and close it with the new content and its claim. -/
theorem twp_store_task {w : Val} {Φ : Val → TProp I} :
    ⊢ cellInv N r l -∗ □ isTaskT r 0 w -∗ Φ hl_val(#()) -∗
      twp (cut (Rank.succ r)) (taskDecT r) (cut (Rank.succ r)) hl(#l ← v(&w)) Φ := by
  iintro #Hinv #Hw HΦ
  imod cellInv_acc (G := taskKnow r) (nspace_subset_cut (Rank.lt_succ r))
    (nspace_subset_cut (Rank.lt_succ r)) $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply twp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iapply cellDecT_taskKnow.2
    iexists w
    isplitl [Hl]
    · iexact Hl
    · iexact Hw
  imodintro
  iexact HΦ

/-! ## Three tasks -/

/-- `skip` is a task of every measure: after the β-step it is the value `#()`. -/
theorem skip_isTaskT : ⊢ isTaskT r n skipV :=
  isTaskT_intro fun _ _ _ => by
    iintro -
    hl_rec
    hl_value
    itrivial

/-- **A stored task of measure `0` opens and updates the invariant that stores it.** The task
that stores itself into the cell is a task of measure `0`, from the handle of the cell, by
coinduction on the knowledge: after its β-step it opens the invariant and stores itself, and the
claim needed to close the invariant is the one being proved, at the knowledge `G` it is proved
against (persistent because the handle is, its own floor because `G` fits). -/
theorem storeSelf_isTaskT : cellInv N r l ⊢ isTaskT r 0 (storeSelfV l) := by
  have hX : cellInv N r l ⊢ iprop(⌜(storeSelfV l, 0) = (storeSelfV l, 0)⌝ ∗ cellInv N r l) := by
    iintro #Hinv
    isplitr
    · ipureintro; rfl
    · iexact Hinv
  refine hX.trans (Claims.tknownAt_coind
    (X := fun c => iprop(⌜c = (storeSelfV l, 0)⌝ ∗ cellInv N r l)) (fun G hG hX c _ => ?_) _)
  have hG' : cellInv N r l ⊢ iprop(□ floor (Rank.succ r) (G (storeSelfV l, 0))) := by
    rw [floor_of_fits (hG.fits _)]
    iintro #Hinv
    imodintro
    iapply hX
    isplitr
    · ipureintro; rfl
    · iexact Hinv
  iintro ⟨%hc, #Hinv⟩
  subst hc
  hl_rec
  imod cellInv_acc (G := G) (nspace_subset_cut (Rank.lt_succ r))
    (nspace_subset_cut (Rank.lt_succ r)) $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply twp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists storeSelfV l
    isplitl [Hl]
    · iexact Hl
    · iapply hG'
      iexact Hinv
  imodintro
  itrivial

/-- The runner: the task that runs whatever task the cell `l` holds. -/
def runCellV (l : Loc) : Val := hl_val(λ _, (!#l) #())

/-- The runner, unfolded: the closure value a program builds for it. -/
theorem runCellV_def : runCellV l = hl_val(λ _, (!#l) #()) := rfl

/-- **The runner is a task of measure `1`**, from the handle of the cell: after its β-step it
runs the content of the cell, a task of measure `0 < 1`, by the hypothesis that the claims below
it run (`twp_run_cell`). -/
theorem runCell_isTaskT : cellInv N r l ⊢ isTaskT r 1 (runCellV l) :=
  isTaskT_intro fun _ _ hrun => by
    iintro #Hinv
    hl_rec
    iapply twp_run_cell (fun t => hrun (t, 0) Nat.zero_lt_one)
    iexact Hinv

/-! ## A closed program that terminates -/

/-- Allocate a cell holding `skip`, store the self-storing task into it, call the runner (which
runs the self-storing task, which stores itself again), then run the cell's content. -/
def mainT : Exp :=
  hl(let l := ref(v(&skipV)); l ← (rec f _ := l ← f); (λ _, (!l) #()) #(); (!l) #())

/-- The program terminates, at the decoder of the development, at the level `Rank.succ r`:
allocate the cell and its invariant (from `□ isTaskT r 0 skipV`), store the self-storing task (a
task of measure `0` from the handle), call the runner (a task of measure `1` from the handle),
and run the cell's content. -/
theorem mainT_twp (hN : NSet.Infinite N) :
    ⊢ twp (cut (Rank.succ r)) (taskDecT r) (cut (Rank.succ r)) mainT (fun _ => iprop(True)) := by
  unfold mainT
  hl_bind
  iapply twp_alloc
  iintro %l Hl
  hl_pures
  imod cellInv_alloc_task (N := N) (r := r) hN $$ [Hl] with #Hinv
  · isplitl [Hl]
    · iexact Hl
    · imodintro
      iapply skip_isTaskT
  hl_bind
  rw [← storeSelfV_def]
  iapply twp_store_task $$ Hinv
  · imodintro
    iapply storeSelf_isTaskT
    iexact Hinv
  -- the pure steps up to the call of the runner's closure value, which is the claim
  hl_pure
  hl_pure
  hl_pure
  rw [← runCellV_def]
  iapply twp_seq
  iapply twp_wand
  isplitl []
  · iapply isTaskT_twp
    iapply runCell_isTaskT
    iexact Hinv
  iintro %v -
  iapply twp_run_cell (fun t => isTaskT_twp)
  iexact Hinv

/-- The closed-world statement: the run of the program from the empty heap terminates
(`twp_total_heap` over the cut at `1`, with the cell at the rank `0`). -/
theorem mainT_total : Relation.StronglyNormalizing ErasedStep ([mainT], (default : State)) :=
  twp_total_heap (S := cut (Rank.succ (0 : Nat))) (d := taskDecT (I := Nat) 0)
    (mainT_twp (N := fun _ => True) NSet.infinite_univ)

end StoredTaskTotal
end NoStepIndex

end
