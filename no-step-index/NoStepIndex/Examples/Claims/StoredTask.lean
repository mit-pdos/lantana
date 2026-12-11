import NoStepIndex.Program.HeapLang
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Invariants
import NoStepIndex.Tower.HeapAdequacy
import NoStepIndex.Tower.Claims

/-! # A task stored in the invariant it opens

Claims against a knowledge that is fixed afterwards (`Claims`, `NoStepIndex/Program/Claims.lean`;
at a level of the tower, `NoStepIndex/Tower/Claims.lean`), on HeapLang.

**Setting.** A shared cell `l` holds a *task*: a value `t` whose call `t #()` is safe. The cell is
protected by the invariant `cellInv N r l = invU N r (.cell l)`, the application label `cell l`
at a rank `r`, in a namespace `N`. The base algebra is the heap (`TBase`). The body of the
invariant holds, next to the cell, the proposition `isTask r t` for the value `t` it holds, and
`isTask r t` is a weakest precondition for `t #()` over the cut at `Rank.succ r`: one that may
open the invariants of rank `r`, this invariant included.

"The body is the weakest precondition at the decoder that this body defines" is an equation of
mixed variance (`pwp` is neither monotone nor antitone in the decoder,
`NoStepIndex/Examples/Blocks/SameInvariantWP.lean`), and it is not solved. Instead:

* the decoder is a function of a *knowledge* `G : Val → TProp I` (`cellDec G`): the cell holds a
  value `t` and the persistent `□ floor (Rank.succ r) (G t)`. The floor makes `cellDec G`
  stratified at every knowledge (`cellDec_stratified`); at a knowledge that fits at
  `Rank.succ r` it is the identity;
* a claim is a value `t`, about the call `t #()` at the mask `cut b`, with the postcondition
  `True` (`tasks b`, a family of claims at the level `b`: `tasks_atLevel`);
* `isTask r` is what is known at the level `Rank.succ r` against the empty ambient interface
  (`Claims.knownAt`): the values whose call is valid at every global knowledge of the level
  (`Claims.GlobalAt`: a knowledge that fits at `Rank.succ r` and contains what is known). It
  fits at `Rank.succ r` (`fits_isTask`), so it is the body of a label of rank `r`, the floor
  leaves the decoder of the development `taskDec r := dec (cellDec (isTask r))`
  (`cellDec_isTask`), and a task is a closed weakest precondition at that decoder, at the level
  `Rank.succ r` (`isTask_pwp`, from `Claims.AtLevel.knownAt_pwp`).

A proof that a value is a task is parametric in the global knowledge `G` (`isTask_intro`,
`isTask_coind`, `isTask_fix`): after one pure step of the call, it is a weakest precondition over
the decoder `cellDec G` against the interface of `G`, "run a claim" at `G` (`Claims.iface`, the
ambient interface being empty), and all it knows of a claim `G t'` read from the cell is that it
can be run (`gwp_run_cell`). The development itself runs what the cell holds as a task
(`run_cell_pwp`): no interface is closed by hand. No step-index and no later modality appear
anywhere.

| Statement | Here |
|---|---|
| a task fits at `Rank.succ r`: it is stored in a label of rank `r` | `fits_isTask` |
| the decoder equation at rank `r` (the floor disappears) | `cellDec_isTask` |
| a task is a closed weakest precondition at the level `Rank.succ r` | `isTask_pwp` |
| introduction, after a pure step, parametric in the global knowledge | `isTask_intro` |
| coinduction: a family of claims; one claim that uses itself | `isTask_coind`, `isTask_fix` |
| run the content of the cell, at a knowledge whose claims run | `gwp_run_cell_of` |
| the same at any knowledge, any interface with "run a claim" | `gwp_run_cell` |
| the same at the decoder of the development, the content run as a task | `run_cell_pwp` |
| store a task into the cell | `gwp_store_task` |
| the knot `λ _, (!#l) #()` is a task | `knot_isTask` |
| the task `rec f _ := #l ← f` that stores itself is a task | `storeSelf_isTask` |
| `λ _, #()` is a task | `skip_isTask` |
| store the knot into the cell and run it; safe from the empty heap | `main_pwp`, `main_safe` |
| a thread storing tasks for ever, next to one running the cell | `mainPar_pwp`, `mainPar_safe` |
| the floor at `r` of the handle is `False` | `floor_cellInv` |

* `knot_isTask`: the knot `knotV l` reads the cell and runs what it reads (Landin's knot). Its
  proof never learns what the cell holds: against the knowledge `G`, the content `t` comes with
  `G t`, which is run by the interface (`Claims.gwp_run`). The handle `cellInv N r l` has the
  rank `Rank.succ r`, and its floor at `r` is `False` (`floor_cellInv`): neither native storage
  nor a floor stores the knot's specification at the rank of the cell
  (`NoStepIndex/Examples/Floor/StoredCodeFloor.lean`, "The boundary"). Here what is stored at
  rank `r` is the claim `isTask r (knotV l)`, which fits at `Rank.succ r`, and its proof uses
  the handle.
* `storeSelf_isTask`: the task `storeSelfV l` stores itself into the cell. To close the invariant
  after the store it needs `G (storeSelfV l)` for the knowledge `G` it is proved against: the
  claim being proved. Coinduction (`isTask_fix`, from `Claims.knownAt_coind` with the family
  `⌜t = storeSelfV l⌝ ∗ cellInv N r l`) gives it from the handle, persistent; the floor is the
  identity at `G`, which fits (`Claims.GlobalAt.fits`).
* `main_pwp`: allocate the cell holding `skipV`, allocate the invariant from `□ isTask r skipV`,
  store the knot (the closure value that the program builds is `knotV l` up to unfolding:
  `knotV_def`), then load the cell and run it, a loop through the store. `main_safe` is the
  closed statement at `I := Nat`, `r := 0`, by `pwp_adequacy_heap` over the cut at `1`.
* `mainPar_pwp`: a forked thread (`storerV`) stores `storeSelfV l` and `knotV l` into the cell for
  ever (by coinduction on its call, `pwp_pcoind`), while the main thread runs the cell's content.

## What was awkward

* *Elaboration needs the family of claims.* `Claims.valid_of_pure_step hstep` times out without
  `(A := tasks …)`: the step `hl(v(&t) #()) -ᵖ-> e'` is matched against `?A.expr ?c` before the
  family is known.
* *The level is written twice.* The family of claims is indexed by its level and so are
  `Claims.knownAt` and `Claims.GlobalAt`: `(tasks (Rank.succ r)).GlobalAt (Rank.succ r) ∅ G`.
* *One claim by coinduction.* `Claims.knownAt_coind` is for a family; the rule for one claim
  that may use itself (`isTask_fix`) takes the family `⌜c = t⌝ ∗ P`.
* *A claim is run with a continuation.* `Claims.gwp_run` concludes from
  `G c ∗ (∀ v, A.post G c v -∗ Φ v)`; to run a claim at its own postcondition (`gwp_run_cell`)
  the trivial continuation is added by hand. For the same reason the development runs a task by
  `isTask_pwp` rather than by `Claims.AtLevel.knownAt_gwp_run`.
* *Closure values are the definitions only up to unfolding.* After `hl_pures` the program's
  closure is the literal value `hl_val(λ _, (!#l) #())`, and `iexact`/`iapply` do not unfold
  `knotV`; `rw [← knotV_def]` folds it.
* *Constant labels.* As in `SameInvariantWP`, `invU_alloc`, `invU_acc` and `invU_nspace` need the
  label functor given (`(U := TU)`, with `(D := …)` or `(B := TBase)`), or `isDefEq` times out.
* *No `ProgramRank` instance for HeapLang in the tower.* The fields `state` and `fork` of
  `Claims.AtLevel` are `fits_heapInterp` and `fits_true` (the state interpretation unfolds by
  `rfl`).
* `gwp_run_cell_of` needs no hypothesis on the knowledge beyond running its claims: the floor in
  the decoder makes it stratified at every knowledge, and running the content takes the claim
  out of the floor (`floor_elim`). -/

noncomputable section

namespace NoStepIndex
namespace StoredTask
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-! ## The setting: cells holding claims of a knowledge -/

/-- The application labels: one per cell. -/
inductive CellLabel where
  /-- The invariant of the cell `l`. -/
  | cell (l : Loc)

/-- The base algebra: the heap, and no further ghost state. -/
abbrev TBase : Type := HeapCam Loc (Option Val) × Unit

/-- The application labels of every rank: the cells, whatever the native carrier. -/
abbrev TU : Type → Type := fun _ => CellLabel

/-- The propositions of the example: the tower at the rank type `I`, over the heap, with the
labels `CellLabel` at every rank. -/
abbrev TProp (I : Type) [Rank I] : Type := IProp I TBase TU

variable {I : Type} [Rank I]

/-- The decoder at the knowledge `G`: the cell `l` holds a value `t` together with a persistent
claim of `t`, floored at the successor of the rank of the label (so the decoder is stratified for
every `G`; at the rank where `G` fits the floor is the identity). (An `abbrev`, so that the proof
mode sees the existential.) -/
abbrev cellDec (G : Val → TProp I) : (r : I) → TU (Carrier TBase TU r) → TProp I
  | r, .cell l => iprop(∃ t : Val, l ↦ t ∗ □ floor (Rank.succ r) (G t))

/-- The decoder is stratified at every knowledge: the floor fits. -/
instance cellDec_stratified (G : Val → TProp I) : Stratified (cellDec G) where
  fits r u := by
    cases u with
    | cell l => exact Fits.exists fun _ => (fits_pointsTo _ _ _).sep fits_floor.intuitionistically

/-- The invariant of the cell `l`: the label `cell l` at the rank `r`, in the namespace `N`. -/
abbrev cellInv (N : Name → Prop) (r : I) (l : Loc) : TProp I := invU N r (CellLabel.cell l)

variable {N : Name → Prop} {r : I} {l : Loc} {t : Val}

/-- Allocation of the invariant of the cell `l` from its body, at the decoder of a knowledge. -/
theorem cellInv_alloc {G : Val → TProp I} {S E : NSet (IName I)} (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace r N) S) :
    cellDec G r (.cell l) ⊢ fupd S (dec (cellDec G)) E E (cellInv N r l) :=
  invU_alloc (U := TU) (D := cellDec G) (CellLabel.cell l) hN hNS

/-- The accessor of the invariant of the cell `l`, at the decoder of a knowledge. -/
theorem cellInv_acc {G : Val → TProp I} {S E : NSet (IName I)}
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    cellInv N r l ⊢ fupd S (dec (cellDec G)) E (NSet.diff E (nspace r N))
      iprop(cellDec G r (.cell l) ∗
        (cellDec G r (.cell l) -∗ fupd S (dec (cellDec G)) (NSet.diff E (nspace r N)) E emp)) :=
  invU_acc (U := TU) (D := cellDec G) (CellLabel.cell l) hS hE

/-- **The floor at `r` of the handle of a cell of rank `r` is `False`**: the handle cannot be
stored at rank `r`, natively or as its floor (`floor_of_entails_exists_tag`). -/
theorem floor_cellInv : floor r (cellInv N r l) ⊢ iprop(False) :=
  floor_of_entails_exists_tag <|
    (invU_nspace (B := TBase) (U := TU) (N := N) (r := r) (CellLabel.cell l)).1.trans <| by
    iintro ⟨%i, -, #Ht⟩
    iexists (r, i), _
    isplit
    · ipureintro; rfl
    · iexact Ht

/-! ## Tasks: what is known at the level `Rank.succ r` -/

/-- The claims of the level `b`: a claim is a value `t`; it is about the call `t #()` at the mask
`cut b`, with the postcondition `True`. -/
def tasks (b : I) : Claims (TProp I) (IName I) (Label I TBase TU) Exp Val Val where
  dec G := dec (cellDec G)
  mask _ := cut b
  expr t := hl(v(&t) #())
  post _ _ _ := iprop(True)

/-- The claims of the level `b` are at the level `b`: world satisfaction over the cut at `b` at
the decoder of every knowledge fits (`fits_wsat`), and so do the heap and the postconditions. -/
theorem tasks_atLevel (b : I) : (tasks b).AtLevel b where
  wsat _ _ := fits_wsat
  mask _ := NSet.Subset.refl _
  post _ _ _ _ := fits_true b
  state σ := fits_heapInterp b (heapOf σ)
  fork _ := fits_true b

/-- `t` is a task of the rank `r`: a claim that is known at the level `Rank.succ r`, against the
empty ambient interface. -/
def isTask (r : I) (t : Val) : TProp I := (tasks (Rank.succ r)).knownAt (Rank.succ r) ∅ t

/-- The decoder of the development: the cells hold tasks. -/
abbrev taskDec (r : I) : Label I TBase TU → TProp I := dec (cellDec (isTask r))

/-- A task of the rank `r` fits at `Rank.succ r`: it is stored at the rank `r`, as the body of an
application label. -/
theorem fits_isTask : Fits (Rank.succ r) (isTask r t) :=
  (tasks_atLevel (Rank.succ r)).fits_knownAt t

/-- The floor at `Rank.succ r` of a task of the rank `r` is the task. -/
theorem isTask_floor : floor (Rank.succ r) (isTask r t) = isTask r t :=
  floor_of_fits fits_isTask

/-- **The decoder equation** at the rank `r`: the cell holds a value and the persistent claim
that it is a task. -/
theorem cellDec_isTask :
    cellDec (isTask r) r (.cell l) ⊣⊢ iprop(∃ t, l ↦ t ∗ □ isTask r t) := by
  show iprop(∃ t, l ↦ t ∗ □ floor (Rank.succ r) (isTask r t)) ⊣⊢ _
  simp only [isTask_floor]
  exact .rfl

/-- **Use.** A task is a closed weakest precondition for its call, at the decoder of the
development, at the level `Rank.succ r`, which opens the invariants of rank `r`. -/
theorem isTask_pwp :
    isTask r t ⊢ pwp (cut (Rank.succ r)) (taskDec r) ∅ ⊥ (cut (Rank.succ r)) hl(v(&t) #())
      (fun _ => iprop(True)) :=
  (tasks_atLevel (Rank.succ r)).knownAt_pwp (c := t)

/-- **Introduction.** A value whose call takes a pure step to `e'` is a task if, at every global
knowledge `G` of the level `Rank.succ r`, `e'` has a weakest precondition over the decoder at
`G`, against the interface of `G`: "run a claim" at `G`. -/
theorem isTask_intro {P : TProp I} {e' : Exp} (hstep : hl(v(&t) #()) -ᵖ-> e')
    (h : ∀ G, (tasks (Rank.succ r)).GlobalAt (Rank.succ r) ∅ G →
      P ⊢ pwp (cut (Rank.succ r)) (dec (cellDec G)) ((tasks (Rank.succ r)).iface ∅ G) ⊥
        (cut (Rank.succ r)) e' (fun _ => iprop(True))) :
    P ⊢ isTask r t :=
  Claims.knownAt_intro (c := t) fun G hG =>
    (h G hG).trans (Claims.valid_of_pure_step (A := tasks (Rank.succ r)) (c := t) hstep)

/-- **Coinduction.** A family `X` of values are tasks if each of them is valid at every global
knowledge of the level `Rank.succ r` that contains `X`. -/
theorem isTask_coind {X : Val → TProp I}
    (h : ∀ G, (tasks (Rank.succ r)).GlobalAt (Rank.succ r) ∅ G → (∀ t, X t ⊢ G t) →
      ∀ t, X t ⊢ (tasks (Rank.succ r)).valid (cut (Rank.succ r)) ∅ G t) (t : Val) :
    X t ⊢ isTask r t :=
  Claims.knownAt_coind h t

/-- **Coinduction for one task.** As `isTask_intro`, where the proof against the knowledge `G`
may also use the claim being proved: `P ⊢ G t` (`isTask_coind` with the family
`⌜c = t⌝ ∗ P`). -/
theorem isTask_fix {P : TProp I} {e' : Exp} (hstep : hl(v(&t) #()) -ᵖ-> e')
    (h : ∀ G, (tasks (Rank.succ r)).GlobalAt (Rank.succ r) ∅ G → (P ⊢ G t) →
      P ⊢ pwp (cut (Rank.succ r)) (dec (cellDec G)) ((tasks (Rank.succ r)).iface ∅ G) ⊥
        (cut (Rank.succ r)) e' (fun _ => iprop(True))) :
    P ⊢ isTask r t := by
  have hP : P ⊢ iprop(⌜t = t⌝ ∗ P) :=
    emp_sep.2.trans (sep_mono_left (pure_intro (PROP := TProp I) rfl))
  refine hP.trans (isTask_coind (X := fun c => iprop(⌜c = t⌝ ∗ P)) (fun G hG hX c => ?_) t)
  iintro ⟨%hc, HP⟩
  subst hc
  have hv := (h G hG (hP.trans (hX c))).trans
    (Claims.valid_of_pure_step (A := tasks (Rank.succ r)) (S := cut (Rank.succ r)) (G := G)
      (c := c) hstep)
  iapply hv
  iexact HP

/-! ## Running and storing the content of the cell -/

/-- **Running the content of the cell**, at the decoder of a knowledge `G` whose claims are run
against `J` at the hypotheses `r'`, `g'`: load the value `t` under the invariant, keep the
persistent `□ floor (Rank.succ r) (G t)`, close the invariant, and run the claim. -/
theorem gwp_run_cell_of {G : Val → TProp I} {J : Iface (TProp I) (IName I) Exp Val}
    {r' g' : NSet (IName I) × Exp × (Val → TProp I) → TProp I}
    (hrun : ∀ t, G t ⊢ gwp (cut (Rank.succ r)) (dec (cellDec G)) J r' g' (cut (Rank.succ r))
      hl(v(&t) #()) (fun _ => iprop(True))) :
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
  iapply hrun
  iapply floor_elim
  iexact Ht

/-- **Running the content of the cell**, at the decoder of any knowledge `G`, against any
interface that contains "run a claim" at `G`, at all hypotheses: the claim `G t` read from the
cell is run by the interface (`Claims.gwp_run`). All that is known of `G t` is that it can be
run. -/
theorem gwp_run_cell {G : Val → TProp I} {J : Iface (TProp I) (IName I) Exp Val}
    (hJ : ((tasks (Rank.succ r)).runSpec G).iface ≤ J)
    {r' g' : NSet (IName I) × Exp × (Val → TProp I) → TProp I} :
    cellInv N r l ⊢ gwp (cut (Rank.succ r)) (dec (cellDec G)) J r' g' (cut (Rank.succ r))
      hl((!#l) #()) (fun _ => iprop(True)) :=
  gwp_run_cell_of fun t =>
    (sep_emp.2.trans (sep_mono_right (forall_intro fun _ => wand_intro emp_sep.1))).trans
      (Claims.gwp_run (A := tasks (Rank.succ r)) (c := t) hJ (NSet.Subset.refl _) rfl)

/-- Running the content of the cell, at the decoder of the development, against the empty
interface: the content is a task (`isTask_pwp`). -/
theorem run_cell_pwp :
    cellInv N r l ⊢ pwp (cut (Rank.succ r)) (taskDec r) ∅ ⊥ (cut (Rank.succ r)) hl((!#l) #())
      (fun _ => iprop(True)) :=
  gwp_run_cell_of fun _ => isTask_pwp

/-- Allocation of the invariant of a cell holding a task, at the decoder of the development. -/
theorem cellInv_alloc_task {w : Val} {E : NSet (IName I)} (hN : NSet.Infinite N) :
    iprop(l ↦ w ∗ □ isTask r w) ⊢ fupd (cut (Rank.succ r)) (taskDec r) E E (cellInv N r l) :=
  (exists_intro (Ψ := fun t => iprop(l ↦ t ∗ □ isTask r t)) w).trans <|
    cellDec_isTask.2.trans (cellInv_alloc hN (nspace_subset_cut (Rank.lt_succ r)))

/-- **Storing a task** into the cell, at the decoder of the development, at all hypotheses: open
the invariant around the store, and close it with the new content and its claim. -/
theorem gwp_store_task {w : Val} {J : Iface (TProp I) (IName I) Exp Val}
    {r' g' : NSet (IName I) × Exp × (Val → TProp I) → TProp I} {Φ : Val → TProp I} :
    ⊢ cellInv N r l -∗ □ isTask r w -∗ Φ hl_val(#()) -∗
      gwp (cut (Rank.succ r)) (taskDec r) J r' g' (cut (Rank.succ r)) hl(#l ← v(&w)) Φ := by
  iintro #Hinv #Hw HΦ
  imod cellInv_acc (G := isTask r) (nspace_subset_cut (Rank.lt_succ r))
    (nspace_subset_cut (Rank.lt_succ r)) $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iapply cellDec_isTask.2
    iexists w
    isplitl [Hl]
    · iexact Hl
    · iexact Hw
  imodintro
  iexact HΦ

/-! ## Three tasks -/

/-- The knot: the task that runs whatever task the cell `l` holds. -/
def knotV (l : Loc) : Val := hl_val(λ _, (!#l) #())

/-- The task that stores itself into the cell `l`. -/
def storeSelfV (l : Loc) : Val := hl_val(rec f _ := #l ← f)

/-- The task that does nothing. -/
def skipV : Val := hl_val(λ _, #())

/-- The knot, unfolded: the closure value a program builds for it. -/
theorem knotV_def : knotV l = hl_val(λ _, (!#l) #()) := rfl

/-- The self-storing task, unfolded: the closure value a program builds for it. -/
theorem storeSelfV_def : storeSelfV l = hl_val(rec f _ := #l ← f) := rfl

/-- **The knot is a task**, from the handle of the cell: after the β-step it runs the content of
the cell (`gwp_run_cell`), whatever it is. -/
theorem knot_isTask : cellInv N r l ⊢ isTask r (knotV l) :=
  isTask_intro (e' := hl((!#l) #())) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun _ _ => gwp_run_cell Iface.le_union_left

/-- **The self-storing task is a task**, from the handle of the cell, by coinduction
(`isTask_fix`): after the β-step it stores itself into the cell, and the claim needed to close
the invariant is the one being proved, at the knowledge `G` it is proved against, persistent
because the handle is, and its own floor because `G` fits. -/
theorem storeSelf_isTask : cellInv N r l ⊢ isTask r (storeSelfV l) := by
  refine isTask_fix (e' := hl(#l ← v(&(storeSelfV l))))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G hG hP => ?_
  have hG' : cellInv N r l ⊢ iprop(□ floor (Rank.succ r) (G (storeSelfV l))) := by
    rw [floor_of_fits (hG.fits _)]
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

/-- `skip` is a task: after the β-step it is the value `#()`. -/
theorem skip_isTask : ⊢ isTask r skipV :=
  isTask_intro (e' := hl(#())) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun _ _ => true_intro.trans (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(True)))

/-! ## A closed program: the knot through the store -/

/-- Allocate a cell holding `skip`, store the knot into it, and run the cell's content: a loop
through the store. -/
def main : Exp := hl(let l := ref(v(&skipV)); l ← (λ _, (!l) #()); (!l) #())

/-- The program is safe, at the decoder of the development, at the level `Rank.succ r`: allocate
the cell and its invariant (from `□ isTask r skipV`), store the knot (a task from the handle),
and run the cell. -/
theorem main_pwp (hN : NSet.Infinite N) :
    ⊢ pwp (cut (Rank.succ r)) (taskDec r) ∅ ⊥ (cut (Rank.succ r)) main (fun _ => iprop(True)) := by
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
  rw [← knotV_def]
  iapply gwp_store_task $$ Hinv
  · imodintro
    iapply knot_isTask
    iexact Hinv
  hl_pures
  iapply run_cell_pwp
  iexact Hinv

/-- The closed-world statement: from the empty heap, no thread of the program ever gets stuck
(`pwp_adequacy_heap` over the cut at `1`, with the cell at the rank `0`). -/
theorem main_safe (es' : List Exp) (σ' : State)
    (hsteps : ([main], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (pwp_adequacy_heap (S := cut (Rank.succ (0 : Nat))) (d := taskDec (I := Nat) 0)
    (φ := fun _ => True) (main_pwp (N := fun _ => True) NSet.infinite_univ) es' σ' hsteps).1

/-! ## Two threads: one stores tasks for ever, the other runs the cell -/

/-- A thread that keeps storing tasks into the cell `l`: the self-storing task, then the knot,
for ever. -/
def storerV : Val := hl_val(rec loop l := l ← (rec f _ := l ← f); l ← (λ _, (!l) #()); loop l)

/-- The coinduction hypothesis of the storer: its call at the cell `l`. -/
abbrev storerHyp (N : Name → Prop) (r : I) (l : Loc) :
    NSet (IName I) × Exp × (Val → TProp I) → TProp I := fun a =>
  iprop(⌜a = (cut (Rank.succ r), hl(v(&storerV) #l), fun _ => iprop(True))⌝ ∗ cellInv N r l)

/-- One round of the storer: after its β-step it stores the two tasks and calls itself again,
which the hypothesis closes. -/
theorem storerHyp_pwp (a : NSet (IName I) × Exp × (Val → TProp I)) :
    storerHyp N r l a ⊢
      pwp (cut (Rank.succ r)) (taskDec r) ∅ (storerHyp N r l) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hinv⟩
  subst ha
  hl_rec_release
  hl_pures
  hl_bind
  rw [← storeSelfV_def]
  iapply gwp_store_task $$ Hinv
  · imodintro
    iapply storeSelf_isTask
    iexact Hinv
  hl_pures
  hl_bind
  rw [← knotV_def]
  iapply gwp_store_task $$ Hinv
  · imodintro
    iapply knot_isTask
    iexact Hinv
  hl_pures
  iapply gwp_base
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- The storer is safe, from the handle of the cell, by coinduction on its call
(`pwp_pcoind`). -/
theorem storer_pwp :
    cellInv N r l ⊢ pwp (cut (Rank.succ r)) (taskDec r) ∅ ⊥ (cut (Rank.succ r))
      hl(v(&storerV) #l) (fun _ => iprop(True)) := by
  iintro #Hinv
  iapply pwp_pcoind (storerHyp_pwp (N := N) (r := r) (l := l))
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- Allocate a cell holding `skip`, fork the storer on it, and run the cell's content. -/
def mainPar : Exp := hl(let l := ref(v(&skipV)); fork(v(&storerV) l); (!l) #())

/-- The two threads are safe: each opens the invariant of the cell around its atomic accesses,
so the stores and the runs interleave freely. The forked thread runs at the mask
`cut (Rank.succ r)`, which contains the name of the cell. -/
theorem mainPar_pwp (hN : NSet.Infinite N) :
    ⊢ pwp (cut (Rank.succ r)) (taskDec r) ∅ ⊥ (cut (Rank.succ r)) mainPar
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

/-- The closed-world statement for the two threads: from the empty heap, however the threads are
interleaved, none of them ever gets stuck. -/
theorem mainPar_safe (es' : List Exp) (σ' : State)
    (hsteps : ([mainPar], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (pwp_adequacy_heap (S := cut (Rank.succ (0 : Nat))) (d := taskDec (I := Nat) 0)
    (φ := fun _ => True) (mainPar_pwp (N := fun _ => True) NSet.infinite_univ) es' σ' hsteps).1

end StoredTask
end NoStepIndex

end
