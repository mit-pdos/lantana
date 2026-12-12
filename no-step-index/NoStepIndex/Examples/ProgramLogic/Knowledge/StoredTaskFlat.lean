import NoStepIndex.Examples.ProgramLogic.Knowledge.StoredTask

/-! # The stored task with no condition on ranks

`NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTask.lean` again, with the uses of ranks
removed, in its setting: the propositions `TProp I B` over any base `B` that has a heap, and the
closed statement at the base `TBase`. The knowledge is the same canonical one:
`isTask S := (tasks S).known S ∅` is what is known among the knowledges that the validity
generates (`Claims.known`), as there. What differs is only that nothing is asked to fit:

* the decoder holds the claim itself, `∃ t, l ↦ t ∗ □ G t`, with no floor (`cellDec`): it is not
  stratified in general;
* the family of claims is not at a level (no `Claims.AtLevel`): its masks and its domain are any
  set of names `S`, and no global knowledge is known to fit.

The invariant rules of a name hold at any decoder (`invU_alloc`, `invU_acc` have no
hypothesis `Stratified`), what is known is consistent with no hypothesis (`Claims.known_pwp`),
and adequacy holds at any decoder (`pwp_adequacy_heap`). So the knot is a task (`knot_isTask`:
against a global knowledge `G`, the claim read from the cell is run by the interface,
`gwp_run_cell`), a task is a closed weakest precondition over the whole domain `S`
(`isTask_pwp`), and the program that stores the knot and runs the cell (`gwp_run_cell_of` with
`isTask_pwp`) is safe from the empty heap (`main_safe`). The rank `r` of the cell occurs only in
its name (`nspace r N`), and the domain `S` is any set of names that contains it.

What this gives up is what `Stratified` and `Fits` are for: world satisfaction at this decoder
is not known to fit (`fits_wsat` asks for `Stratified`), so no judgment over this decoder is
stored natively or as a floor, and a task is not a proposition of a known rank. The version with
the floor and the claims at a level (`StoredTask`,
`NoStepIndex/ProgramLogic/Knowledge/ClaimsTower.lean`) keeps both.

## What was awkward

As in `StoredTask`: `invU_alloc` and `invU_acc` need the world, the signature and the decoder
given (`(GF := Over TU RegF) (U := TU)`, `(D := …)`). -/

noncomputable section

namespace NoStepIndex
namespace StoredTaskFlat
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open StoredTask (CellLabel TBase TU TProp cellInv skipV knotV knotV_def)

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The decoder at the knowledge `G`, with no floor: the cell `l` holds a value `t` together with
the persistent claim `G t`. It is not stratified in general. -/
abbrev cellDec (G : Val → TProp I B) : (r : I) → TU (Carrier B (Over TU RegF) r) → TProp I B
  | _, .cell l => iprop(∃ t : Val, l ↦ t ∗ □ G t)

/-- The claims over the domain `S`: a claim is a value `t`; it is about the call `t #()` at the
mask `S`, with the postcondition `True`. -/
abbrev tasks (S : NSet (IName I)) :
    Claims (TProp I B) (IName I) (Label I B (Over TU RegF) TU) Exp Val Val where
  dec G := dec (cellDec G)
  mask _ := S
  expr t := hl(v(&t) #())
  post _ _ _ := iprop(True)

/-- `t` is a task over `S`: a claim that is known over `S`, against the empty ambient
interface. -/
def isTask (S : NSet (IName I)) (t : Val) : TProp I B := (tasks S).known S ∅ t

variable {N : Name → Prop} {r : I} {l : Loc} {t : Val} {S : NSet (IName I)}

/-- **Use.** A task is a closed weakest precondition for its call over the whole domain, at the
decoder of the tasks. No hypothesis on ranks. -/
theorem isTask_pwp :
    isTask (B := B) S t ⊢
      pwp S (dec (cellDec (isTask S))) ∅ ⊥ S hl(v(&t) #()) (fun _ => iprop(True)) :=
  Claims.known_pwp

/-- Running the content of the cell, at the decoder of a knowledge `G` whose claims are run
against `J` at the hypotheses `r'`, `g'`. -/
theorem gwp_run_cell_of {G : Val → TProp I B} {J : Iface (TProp I B) (IName I) Exp Val}
    {r' g' : NSet (IName I) × Exp × (Val → TProp I B) → TProp I B}
    (hS : NSet.Subset (nspace r N) S)
    (hrun : ∀ t, G t ⊢ gwp S (dec (cellDec G)) J r' g' S hl(v(&t) #()) (fun _ => iprop(True))) :
    cellInv N r l ⊢ gwp S (dec (cellDec G)) J r' g' S hl((!#l) #()) (fun _ => iprop(True)) := by
  iintro #Hinv
  hl_bind
  imod invU_acc (GF := Over TU RegF) (U := TU) (D := cellDec G) (CellLabel.cell l) hS hS $$ Hinv
    with ⟨⟨%t, Hl, #Ht⟩, Hclose⟩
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

/-- Running the content of the cell, at the decoder of any knowledge `G`, against any interface
that contains "run a claim" at `G` (`Claims.gwp_run_post`). -/
theorem gwp_run_cell {G : Val → TProp I B} {J : Iface (TProp I B) (IName I) Exp Val}
    (hS : NSet.Subset (nspace r N) S) (hJ : ((tasks S).runSpec G).iface ≤ J)
    {r' g' : NSet (IName I) × Exp × (Val → TProp I B) → TProp I B} :
    cellInv N r l ⊢ gwp S (dec (cellDec G)) J r' g' S hl((!#l) #()) (fun _ => iprop(True)) :=
  gwp_run_cell_of hS fun _ => (tasks S).gwp_run_post hJ (NSet.Subset.refl _) rfl

/-- The knot is a task, from the handle of the cell. -/
theorem knot_isTask (hS : NSet.Subset (nspace r N) S) :
    cellInv N r l ⊢ isTask (B := B) S (knotV l) :=
  (tasks S).known_intro_pure_step (e' := hl((!#l) #()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun _ _ => gwp_run_cell hS Iface.le_union_left

/-- `skip` is a task. -/
theorem skip_isTask : ⊢ (isTask S skipV : TProp I B) :=
  (tasks S).known_intro_pure_step (e' := hl(#()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun _ _ => true_intro.trans (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(True)))

/-- Allocate a cell holding `skip`, store the knot into it, and run the cell's content. -/
def main : Exp := hl(let l := ref(v(&skipV)); l ← (λ _, (!l) #()); (!l) #())

/-- The program is safe over any domain `S` that contains the names of the cell. -/
theorem main_pwp (hN : NSet.Infinite N) (hS : NSet.Subset (nspace r N) S) :
    ⊢ pwp S (dec (cellDec (isTask (B := B) S))) ∅ ⊥ S main (fun _ => iprop(True)) := by
  unfold main
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod invU_alloc (GF := Over TU RegF) (U := TU) (D := cellDec (isTask S)) (N := N) (r := r)
    (CellLabel.cell l) hN hS $$ [Hl] with #Hinv
  · iexists skipV
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iapply skip_isTask
  hl_bind
  rw [← knotV_def]
  imod invU_acc (GF := Over TU RegF) (U := TU) (D := cellDec (isTask S)) (N := N) (r := r)
    (CellLabel.cell l) hS hS $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists knotV l
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iapply knot_isTask (N := N) (r := r) hS
      iexact Hinv
  imodintro
  hl_pures
  iapply gwp_run_cell_of (G := isTask S) hS fun _ => isTask_pwp
  iexact Hinv

/-- The closed-world statement: from the empty heap, no thread of the program ever gets
stuck (`pwp_adequacy_heap` at the base `TBase`, over the cut at `1`, with the cell at the
rank `0`). -/
theorem main_safe (es' : List Exp) (σ' : State)
    (hsteps : ([main], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (pwp_adequacy_heap (S := cut (Rank.succ (0 : Nat)))
    (d := dec (cellDec (I := Nat) (B := TBase) (isTask (cut (Rank.succ (0 : Nat))))))
    (φ := fun _ => True)
    (main_pwp (N := fun _ => True) (r := (0 : Nat)) NSet.infinite_univ
      (nspace_subset_cut (Rank.lt_succ (0 : Nat)))) es' σ' hsteps).1

end StoredTaskFlat
end NoStepIndex

end
