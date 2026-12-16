module

public import NoStepIndex.Examples.ProgramLogic.Formula.World
public import NoStepIndex.HeapLang.Laws

/-! # The plain weakest precondition at what is known is not a known claim

The witness of a limit of `docs/two-foundations.md` §5: a known claim gives the plain weakest
precondition at what is known (`Claims.known_pwp`), and the converse fails, at the world of
`Examples/ProgramLogic/Formula/World.lean`, for a load with the postcondition `True`
(`not_known_of_plain`). The invariant `cellInv x` holds a claim that what is known reads as the
cell `x ↦ #0`, so at what is known it gives the plain weakest precondition of the load `!x`; at
the top knowledge, which is global, it holds `True`, so a known claim of the load would hold on
the empty heap, where the load is stuck. So no rule turns the plain weakest precondition into a
known claim in a negative position (`not_negative_elim_plain`) or through a wand
(`not_known_wand_of_plain_wand`); the rules that give a known claim ask for a plain weakest
precondition at every global knowledge (`Claims.known_of_plain`). At the level of lattices the
same fact is `TwoClaims.second_not_known`.

The load is stuck on the empty heap; the conversion fails also for a task that takes a step on
every heap (`Examples/ProgramLogic/Formula/PlainNotKnownTask.lean`).

Main statements: `not_known_of_plain`, `not_negative_elim_plain`,
`not_known_wand_of_plain_wand`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Formula.PlainNotKnown
open Formula.World
open Iris Iris.BI Iris.ProofMode ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals

/-- The top knowledge is global: it is the meet of nothing. -/
theorem global_top : Global top := Lattice.generated_true

/-- The mask without the invariants of the rank `0` in the namespace of every local name. -/
abbrev hole : Mask := ⟨NSet.diff domain (nspace 0 NSet.univ), fun _ hk => hk.1⟩

/-- The claim of the cell `x`: the value `#()`, at the mask `hole`, with the native
postcondition `x ↦ #0`. -/
abbrev cellClaim (x : Loc) : C := Encoded.claim (L := level) hole hl(#()) fun _ => pt x hl_val(#0)

/-- The invariant that holds the claim `cellClaim x` at the knowledge. -/
abbrev cellInv (x : Loc) : Logic := (Encoded.call (L := level) (cellClaim x)).handle NSet.univ

/-- The claim of the load `!x`, at the full mask, with the postcondition `True`. -/
abbrev loadClaim (x : Loc) : C := Encoded.claim (L := level) full hl(!#x) fun _ => Encoded.fact True

variable (x : Loc)

theorem cellClaim_post (G : Know) (v : Val) :
    level.eval G ((cellClaim x).post v) = iprop(x ↦ hl_val(#0)) :=
  lift_repr (fits_pointsTo 0 x (some hl_val(#0)))

theorem cellClaim_known : x ↦ hl_val(#0) ⊢ World.known (cellClaim x) := by
  refine Claims.known_intro (A := claims) (c := cellClaim x) fun G _ =>
    Entails.trans ?_ Claims.valid_of_wpPre
  change x ↦ hl_val(#0) ⊢ fupd domain (claims.dec G) hole.val hole.val
    (fupd domain (claims.dec G) hole.val hole.val (level.eval G ((cellClaim x).post hl_val(#()))))
  rw [cellClaim_post]
  exact fupd_intro.trans fupd_intro

theorem cellClaim_run :
    World.known (cellClaim x) ⊢
      fupd domain (claims.dec World.known) hole.val hole.val iprop(x ↦ hl_val(#0)) := by
  rw [← cellClaim_post x World.known hl_val(#())]
  exact (level.run _).trans (pwp_value_inv (v := hl_val(#())))

theorem cellInv_alloc :
    x ↦ hl_val(#0) ⊢ fupd domain (claims.dec World.known) domain domain (cellInv x) :=
  (cellClaim_known x).trans ((Encoded.call (cellClaim x)).handle_alloc World.known
    NSet.infinite_univ)

theorem plain_of_cellInv : cellInv x ⊢ plain (loadClaim x) := by
  change cellInv x ⊢ pwp domain (claims.dec World.known) ∅ ⊥ domain hl(!#x) (fun _ => iprop(⌜True⌝))
  iintro #H
  imod (Encoded.call (cellClaim x)).handle_acc World.known (sub _) $$ H with ⟨HC, Hclose⟩
  isimp only [Encoded.call_pred] at HC
  imod cellClaim_run x $$ HC with Hx
  iapply gwp_load $$ Hx
  iintro Hx
  imod Hclose $$ [Hx]
  · isimp only [Encoded.call_pred]
    iapply cellClaim_known x
    iexact Hx
  imodintro
  ipureintro
  trivial

theorem cellInv_alloc_top : ⊢ fupd domain (claims.dec top) domain domain (cellInv x) :=
  true_intro.trans ((Encoded.call (cellClaim x)).handle_alloc top NSet.infinite_univ)

theorem load_stuck : ¬Reducible (hl(!#x), (default : State)) := by
  rintro ⟨obs, e', σ', efs, hstep⟩
  have hsub : EctxLanguage.SubredexesAreValues hl(!#x) :=
    EctxItemLanguage.subredexes_are_values fun Ki e' heq => by
      cases Ki <;> cases heq
      rfl
  cases EctxLanguage.baseStep_of_primStep hstep hsub with
  | loadS _ v _ hv =>
    have hempty : (default : State).get? x = none := by rfl
    rw [hempty] at hv
    contradiction

/-- The invariant does not give the known claim of the load: a known claim is valid at the top
knowledge, where the invariant is free, and on the empty heap the load is stuck. -/
theorem not_known_of_cellInv : ¬(cellInv x ⊢ World.known (loadClaim x)) := by
  intro h
  have hv : cellInv x ⊢ claims.valid domain ∅ top (loadClaim x) :=
    h.trans (global_top.known_le_apply (loadClaim x))
  have none : toVal (claims.expr (loadClaim x)) = Option.none := rfl
  unfold Claims.valid at hv
  replace hv := hv.trans wpStep_empty.1
  rw [wpPre_of_toVal_none none] at hv
  have hb : ✓ ((HeapCam.auth (heapOf default), unit) : Base) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  refine fupd_soundness_mask (S := domain) (E := NSet.empty)
    (d := claims.dec top) (φ := False) hb ?_
  change (stateInterp (default : State) : Logic) ⊢ _
  iintro HSI
  imod cellInv_alloc_top x with H
  imod hv $$ H with H
  imod H $$ HSI with ⟨%hr, -⟩
  exact (load_stuck x hr).elim

/-- The plain weakest precondition at what is known does not give the known claim, for the load
`!x` with the postcondition `True`. -/
theorem not_known_of_plain : ¬(plain (loadClaim x) ⊢ World.known (loadClaim x)) :=
  fun h => not_known_of_cellInv x ((plain_of_cellInv x).trans h)

theorem known_of_cell : x ↦ hl_val(#0) ⊢ World.known (loadClaim x) := by
  refine claims.known_of_plain fun G _ => ?_
  change x ↦ hl_val(#0) ⊢ pwp domain (claims.dec G) ∅ ⊥ domain hl(!#x) (fun _ => iprop(⌜True⌝))
  iintro Hx
  iapply gwp_load $$ Hx
  iintro -
  ipureintro
  trivial

/-- The state whose heap has the one cell `l`, holding `v`. -/
def cellState (l : Loc) (v : Val) : State := (default : State).initHeap l 1 (some v)

theorem heapOf_cellState_self (l : Loc) (v : Val) : heapOf (cellState l v) l = some (some v) :=
  heapOf_initHeap_one_self _ _ _

/-- The known claim of the load is inhabited: a valid initial resource owns a heap with the cell
`x` and the known claim. -/
theorem known_inhabited : ∃ b : Base, ✓ b ∧
    ((ownBase b : Logic) ⊢ stateInterp (cellState x hl_val(#0)) ∗ World.known (loadClaim x)) := by
  obtain ⟨b, hb, h⟩ := exists_heap_init_one (I := Ordinal.{0}) (GF := GF) (G := Unit)
    (heapOf_cellState_self x hl_val(#0))
  exact ⟨b, hb, h.trans (sep_mono_right (known_of_cell x))⟩

/-- No negative elimination by the plain weakest precondition: at `P` the known claim itself it
would give `not_known_of_plain`. -/
theorem not_negative_elim_plain :
    ¬∀ P : Logic, (World.known (loadClaim x) -∗ P) ⊢ (plain (loadClaim x) -∗ P) := by
  intro h
  refine not_known_of_plain x ?_
  exact emp_sep.2.trans (wand_elim (show ⊢ plain (loadClaim x) -∗ World.known (loadClaim x) from
    (wand_intro emp_sep.1).trans (h _)))

/-- The claim of the no-op `(λ _, #()) #()`: the claim of a task. -/
abbrev skipClaim : C := task hl_val(λ _, #()) hl_val(#())

theorem skip_known : ⊢ World.known skipClaim :=
  claims.known_intro_pure_step (S := domain) (c := skipClaim) (e' := hl(#()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    (fun _ _ => (pure_intro True.intro).trans
      (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(⌜True⌝))))

/-- A wand between plain weakest preconditions does not give one between known claims, even when
its input is known for free: at what is known the invariant gives such a wand from the no-op to
the load. -/
theorem not_known_wand_of_plain_wand :
    ¬((plain skipClaim -∗ plain (loadClaim x)) ⊢
      (World.known skipClaim -∗ World.known (loadClaim x))) := by
  intro h
  have make : cellInv x ⊢ plain skipClaim -∗ plain (loadClaim x) :=
    wand_intro (sep_elim_left.trans (plain_of_cellInv x))
  exact not_known_of_cellInv x <| sep_emp.2.trans <|
    (sep_mono (make.trans h) skip_known).trans wand_elim_left

end Formula.PlainNotKnown
end NoStepIndex

end

end
