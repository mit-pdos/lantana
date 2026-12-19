module

public import NoStepIndex.Tests.ProgramLogic.Formula.World
public import NoStepIndex.HeapLang.Laws

/-! # The plain weakest precondition at what is known is not a known claim

The witness of a limit of `docs/two-foundations.md` §5: a known call claim gives the plain weakest
precondition at what is known (`Theory.known_plain`), and the converse fails, at the world of
`Tests/ProgramLogic/Formula/World.lean`, for a load with the postcondition `True`
(`not_known_of_plain`). The invariant `cellInv l` holds a claim that what is known reads as the
cell `l ↦ #0`, so at what is known it gives the plain weakest precondition of the load `!l`; at
the top knowledge, which is generated, it holds `True`, so a known claim of the load would hold on
the empty heap, where the load is stuck. So no rule turns the plain weakest precondition into a
known claim in a negative position (`not_negative_elim_plain`) or through a wand
(`not_known_wand_of_plain_wand`); the rules that give a known claim ask for a plain weakest
precondition at every generated knowledge (`Theory.known_of_wp`). At the level of lattices the
same fact is `Foundations.TwoClaims.second_not_known`.

The load is stuck on the empty heap; the conversion fails also for a task that takes a step on
every heap (`Limits/ProgramLogic/PlainNotKnownTask.lean`).

Main statements: `not_known_of_plain`, `not_negative_elim_plain`,
`not_known_wand_of_plain_wand`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Limits.ProgramLogic.PlainNotKnown
open NoStepIndex.Formula
open Tests.ProgramLogic.Formula
open Tests.ProgramLogic.Formula.World
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals

/-- The top knowledge is generated: it is the meet of nothing. -/
theorem generated_top : World.Generated top := theory.generated_true

/-- The mask inside the invariant `cellInv l`: the full mask without its namespace, which is every
name. -/
abbrev hole : NSet Name := NSet.univ \ NSet.univ

/-- The claim of the cell `l`: the value `#()`, at the mask `hole`, with the native
postcondition `l ↦ #0`. -/
abbrev cellClaim (l : Loc) : CallClaim := World.callClaim hole hl(#()) fun _ => pt l hl_val(#0)

/-- The invariant that holds the claim `cellClaim l` at the knowledge. -/
abbrev cellInv (l : Loc) : WProp := (Code.call (L := level) (cellClaim l)).handle NSet.univ

/-- The claim of the load `!l`, at the full mask, with the postcondition `True`. -/
abbrev loadClaim (l : Loc) : CallClaim := World.callClaim NSet.univ hl(!#l) fun _ => Code.pure True

variable (l : Loc)

theorem cellClaim_post (G : Know) (v : Val) :
    level.eval G (callPost (cellClaim l) v) = iprop(l ↦ hl_val(#0)) :=
  Code.eval_callPost_callClaim G hole hl(#()) _ v

theorem cellClaim_known : l ↦ hl_val(#0) ⊢ World.known (cellClaim l) :=
  theory.known_of_wp fun _ _ =>
    gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(l ↦ hl_val(#0)))

theorem cellClaim_run :
    World.known (cellClaim l) ⊢
      level.fupdAt World.known hole hole iprop(l ↦ hl_val(#0)) :=
  (theory.known_wp hole hl(#()) fun _ => pt l hl_val(#0)).trans (pwp_value_inv (v := hl_val(#())))

theorem cellInv_alloc :
    l ↦ hl_val(#0) ⊢ level.fupdAt World.known NSet.univ NSet.univ (cellInv l) :=
  (cellClaim_known l).trans ((Code.call (cellClaim l)).handle_alloc World.known NSet.univ)

theorem plain_of_cellInv : cellInv l ⊢ plain (loadClaim l) := by
  rw [plain, Theory.plain_callClaim]
  iintro #H
  imod (Code.call (cellClaim l)).handle_acc World.known (NSet.subset_univ _) $$ H
      with ⟨HC, Hclose⟩
  imod cellClaim_run l $$ HC with Hx
  iapply gwp_load $$ Hx
  iintro Hx
  imod Hclose $$ [Hx]
  · iapply cellClaim_known l $$ Hx
  imodintro
  ipureintro
  trivial

theorem cellInv_alloc_top : ⊢ level.fupdAt top NSet.univ NSet.univ (cellInv l) :=
  true_intro.trans ((Code.call (cellClaim l)).handle_alloc top NSet.univ)

theorem load_stuck : ¬Reducible (hl(!#l), (default : State)) := by
  rintro ⟨obs, e', σ', efs, hstep⟩
  have hsub : EctxLanguage.SubredexesAreValues hl(!#l) :=
    EctxItemLanguage.subredexes_are_values fun Ki e' heq => by
      cases Ki <;> cases heq
      rfl
  cases EctxLanguage.baseStep_of_primStep hstep hsub with
  | loadS _ v _ hv =>
    have hempty : (default : State).get? l = none := by rfl
    rw [hempty] at hv
    contradiction

/-- The invariant does not give the known claim of the load: a known claim is valid at the top
knowledge, where the invariant is free, and on the empty heap the load is stuck. -/
theorem not_known_of_cellInv : ¬(cellInv l ⊢ World.known (loadClaim l)) := by
  intro h
  have hv : cellInv l ⊢ theory.valid top (loadClaim l) :=
    h.trans (generated_top.known_le_valid _)
  rw [theory.valid_call top (loadClaim l)] at hv
  have none : toVal (callExpr (loadClaim l)) = Option.none := rfl
  rw [Claims.valid_eq] at hv
  have hpre := Code.eval_callPre_callClaim (L := level) top NSet.univ hl(!#l)
    fun _ : Val => Code.pure True
  replace hv := (sep_true_mpr.trans <| (sep_mono_right (BiEntails.of_eq hpre).2).trans
    (wand_elim hv)).trans wpStep_empty.1
  rw [wpPre_of_toVal_none none] at hv
  have hb : ✓ ((HeapView.Auth (.own 1)
      (Std.PartialMap.map (fun v => toAgree ⟨v⟩) (default : State).heap), unit) : Base) :=
    ⟨HeapView.auth_one_valid, unit_valid⟩
  refine fupd_soundness_mask (β := level.bound) (E := ∅)
    (d := level.dec top) (φ := False) hb ?_
  change (stateInterp (default : State) : WProp) ⊢ _
  iintro HSI
  imod cellInv_alloc_top l with H
  imod hv $$ H with H
  imod H $$ HSI with ⟨%hr, -⟩
  exact (load_stuck l hr).elim

/-- The plain weakest precondition at what is known does not give the known claim, for the load
`!l` with the postcondition `True`. -/
theorem not_known_of_plain : ¬(plain (loadClaim l) ⊢ World.known (loadClaim l)) :=
  fun h => not_known_of_cellInv l ((plain_of_cellInv l).trans h)

theorem known_of_cell : l ↦ hl_val(#0) ⊢ World.known (loadClaim l) := by
  refine theory.known_of_wp fun G _ => ?_
  iintro Hx
  iapply gwp_load $$ Hx
  iintro -
  ipureintro
  trivial

/-- The state whose heap has the one cell `l`, holding `v`. -/
def cellState (l : Loc) (v : Val) : State := (default : State).initHeap l 1 (some v)

theorem get?_cellState (l : Loc) (v : Val) : (cellState l v).get? l = some (some v) := by
  rw [cellState, HeapLang.State.initHeap_singleton]
  exact Std.LawfulPartialMap.get?_insert_eq rfl

/-- The known claim of the load is inhabited: a valid initial resource owns a heap with the cell
`l` and the known claim. -/
theorem known_inhabited : ∃ b : Base, ✓ b ∧
    ((ownBase b : WProp) ⊢
      stateInterp (cellState l hl_val(#0)) ∗ World.known (loadClaim l)) := by
  obtain ⟨b, hb, h⟩ := exists_heap_init_one (GF := GF) (B' := Unit)
    (get?_cellState l hl_val(#0))
  exact ⟨b, hb, h.trans (sep_mono_right (known_of_cell l))⟩

/-- No negative elimination by the plain weakest precondition: at `P` the known claim itself it
would give `not_known_of_plain`. -/
theorem not_negative_elim_plain :
    ¬∀ P : WProp, (World.known (loadClaim l) -∗ P) ⊢ (plain (loadClaim l) -∗ P) := by
  intro h
  refine not_known_of_plain l ?_
  exact emp_sep.2.trans (wand_elim (show ⊢ plain (loadClaim l) -∗
    World.known (loadClaim l) from (wand_intro emp_sep.1).trans (h _)))

/-- The claim of the no-op `(λ _, #()) #()`: the claim of a task. -/
abbrev skipClaim : CallClaim := task hl_val(λ _, #()) hl_val(#())

theorem skip_known : ⊢ World.known skipClaim :=
  theory.known_intro_pure_step (p := fun _ => Code.pure True) (e' := hl(#())) purePrimStep_beta
    fun _ _ => (pure_intro True.intro).trans
      (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(⌜True⌝)))

/-- A wand between plain weakest preconditions does not give one between known claims, even when
its input is known for free: at what is known the invariant gives such a wand from the no-op to
the load. -/
theorem not_known_wand_of_plain_wand :
    ¬((plain skipClaim -∗ plain (loadClaim l)) ⊢
      (World.known skipClaim -∗ World.known (loadClaim l))) := by
  intro h
  have make : cellInv l ⊢ plain skipClaim -∗ plain (loadClaim l) :=
    wand_intro (sep_elim_left.trans (plain_of_cellInv l))
  exact not_known_of_cellInv l <| sep_emp.2.trans <|
    (sep_mono (make.trans h) skip_known).trans wand_elim_left

end Limits.ProgramLogic.PlainNotKnown
end NoStepIndex

end
