module

public import NoStepIndex.Extensions.ProgramLogic.Knowledge.Guarded
public import NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask

/-! # Stored tasks by the guarded rules

The tasks of `Tests/ProgramLogic/Knowledge/StoredTask.lean`, stored at the rank of the invariant
they open, proved with `Claims.cofix_step` and `Claims.resume` alone. A callback that installs
itself runs the previous occupant and then returns (`swap_task`), and a closed client of it is safe
and returns 42 (`safe`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Knowledge.GuardedStored
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation Ordinals
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask

variable {N : NSet Name} {r : Ordinal.{0}} {l : Loc} {t : Val}

/-- `t` is a task of the rank `r`: the known claim itself, with no judgment of its own. -/
def task (r : Ordinal.{0}) (t : Val) : WProp := tasks.known (.rank (Rank.succ r)) ∅ t

theorem task_eq : task r t = isTask r t := rfl

theorem storable : Fits (Rank.succ r) (task r t) :=
  (tasks_atRank _).fits_known t

/-- Run an unknown task from the cell that licenses this very kind of task. -/
theorem knot_task : cellInv N r l ⊢ task r (knot l) :=
  tasks.cofix_step (e' := hl((!#l) #())) purePrimStep_beta fun _ _ =>
    wand_intro <| sep_elim_left.trans <| gwp_run_cell_of fun t =>
      sep_true_mpr.trans (tasks.resume (c := t) rfl)

/-- The coinduction hypothesis supplies the token to close the invariant. -/
theorem store_task : cellInv N r l ⊢ task r (storeSelf l) := by
  refine tasks.cofix_step (e' := hl(#l ← &(storeSelf l))) purePrimStep_beta fun G ih => ?_
  iintro #Hinv -
  imod cellInv_acc (D := cellInterp G) (NSet.subset_univ N) $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists storeSelf l
    iframe Hl
    imodintro
    iapply ih $$ Hinv
  imodintro
  itrivial

/-- Discharge the tokens. This WP mentions neither an operation nor a free hypothesis. -/
theorem task_wp :
    task r t ⊢ pwp (.rank (Rank.succ r)) (dec (cellInterp (task r))) ∅ ⊥
      ⊤ hl(&t #()) (fun _ => iprop(True)) :=
  Claims.known_plain.trans <| sep_true_mpr.trans wand_elim_left

/-- This callback installs itself, runs the previous occupant, then returns 7.
The call to the old occupant is in non-tail position. -/
abbrev swap (l : Loc) : Val := hl_val(rec self _ := xchg(#l, self) #(); #7)

theorem swap_task : cellInv N r l ⊢ task r (swap l) := by
  refine tasks.cofix_step (e' := hl(xchg(#l, &(swap l)) #(); #7)) purePrimStep_beta
    fun G ih => ?_
  iintro #Hinv -
  wp_pures
  wp_bind
  imod cellInv_acc (D := cellInterp G) (NSet.subset_univ N) $$ Hinv with ⟨⟨%t, Hl, #Ht⟩, Hclose⟩
  iapply gwp_xchg $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists swap l
    iframe Hl
    imodintro
    iapply ih $$ Hinv
  imodintro
  wp_bind
  iapply gwp_wand
  isplitr
  · iapply (sep_true_mpr.trans (tasks.resume (G := G) (c := t) rfl)) $$ Ht
  · iintro %w -
    wp_pures
    itrivial

/-- A closed program with one allocated cell and a nontrivial final postcondition. -/
def client : Exp :=
  hl(let l := ref(#()); l ← (rec f _ := l ← f);
    (rec self _ := xchg(l, self) #(); #7) #(); #42)

theorem client_wp (r : Ordinal.{0}) :
    ⊢ pwp (.rank (Rank.succ r)) (dec (cellInterp (task r))) ∅ ⊥ ⊤ client
      (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
  unfold client
  wp_bind
  iapply gwp_alloc
  iintro %l Hl
  wp_pures
  wp_bind
  iapply gwp_store $$ Hl
  iintro Hl
  imod invAt_alloc_self (r := r) (CellU.cell l) ⊤ $$ [Hl] with #Hinv
  · iintro #Hinv
    iexists _
    iframe Hl
    imodintro
    have hs := store_task (r := r) (N := ⊤) (l := l)
    unfold storeSelf at hs
    iapply hs $$ Hinv
  wp_seq
  wp_closure
  wp_bind
  iapply gwp_wand
  isplitr
  · iapply task_wp (t := swap l)
    iapply swap_task $$ Hinv
  · iintro %v -
    wp_pures
    ipureintro
    rfl

theorem safe (σ : Iris.HeapLang.State) :
    Adequate client σ (fun v => v = hl_val(#42)) :=
  pwp_adequacy_heap (client_wp Rank.zero)

end Tests.ProgramLogic.Knowledge.GuardedStored
end NoStepIndex

end
