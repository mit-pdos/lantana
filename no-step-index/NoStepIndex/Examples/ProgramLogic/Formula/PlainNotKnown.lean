import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.HeapLang.Laws

/-! # The plain weakest precondition at what is known is not a known claim

A known claim gives the plain weakest precondition at what is known (`Claims.known_pwp`); the
converse fails, at the HeapLang world of the formula language
(`Examples/ProgramLogic/Formula/World.lean`), for a load and a postcondition `True`: a limit of
`docs/two-foundations.md` §5. So no rule turns the plain weakest precondition at what is known
into a known claim in general: not in a positive position, not on the input of a negative position
(`Claims.negative_elim` asks for what gives the known claim; `Claims.withdraw` asks for a bridge at
a negative claim), and not on the output of a mixed position (`Claims.mixed_intro` proves the
validity of the output; `Claims.deposit` asks for a bridge at a positive claim). The rules of
`ProgramLogic/Knowledge/Positions.lean` that give a known claim ask for a plain weakest
precondition at *every* global knowledge (`Claims.known_of_plain`), or over a smaller world that
every global world extends (`Claims.known_of_subWorld`); this file shows that what is known alone
does not suffice.

**The witness.** The claim of the cell `x` (`cellClaim x`) is about the value `#()`, at the mask
without the invariants of the rank `0` (`hole`), with the native postcondition `x ↦ #0`: a known
claim of it is the points-to, at the mask `hole` (`cellClaim_known`, `cellClaim_run`). The
invariant `cellInv x` holds the claim `cellClaim x` at the knowledge (a call leaf, `Encoded.call`).

* At what is known, the invariant is allocated from the cell (`cellInv_alloc`), and it gives the
  plain weakest precondition of the load `!x` (`loadClaim x`, with the postcondition `True`): open
  it, run the known claim to get the cell, load, give the cell back as a known claim, close
  (`plain_of_cellInv`).
* At the top knowledge `top`, where every claim is `True`, the same invariant is allocated from
  nothing (`cellInv_alloc_top`): its body reads as `True`. The top knowledge is global
  (`global_top`): it is the meet of nothing. So a known claim of the load would be valid at
  `top`, from the invariant alone, on the empty heap, where the load is stuck (`load_stuck`). The
  invariant does not give the known claim (`not_known_of_cellInv`), and neither does the plain
  weakest precondition at what is known (`not_known_of_plain`).

The global knowledge that separates the two is `top`. The plain weakest precondition at what is
known is about the world at what is known, where the invariant holds the cell; a known claim is
valid at every global knowledge, `top` included, where the invariant holds nothing. Both endpoints
are inhabited: the cell itself gives the known claim of the load (`known_of_cell`), from a valid
initial resource (`known_inhabited`).

**The positions.** Write `K` for what is known (`known`) and `W c` for the plain weakest
precondition at what is known (`plain c`). The negative position: `(K c -∗ P) ⊢ (W c -∗ P)` for
every `P` would give `W c ⊢ K c` at `P = K c` (`not_negative_elim_plain`). The mixed position: a
wand between plain weakest preconditions does not give one between known claims, even when its
input is a known claim for free (`not_known_wand_of_plain_wand`, with the known no-op
`skipClaim`, the claim of a task of the world).

**The theory.** What is known is consistent, `known V ≤ V (known V)`, and a fixed point only in
the regimes (`docs/two-foundations.md`, §3 and §5). The plain weakest precondition at what is
known is valid at what is known (`Claims.valid_of_plain`); what this file refutes is the converse
inclusion `V (known V) ≤ known V` for programs. At the level of lattices the same fact is
`Examples/Model/Foundations/TwoClaims.lean`: the second claim is valid at what is
known (what is known omits it) and is not known (`TwoClaims.second_not_known`). Here the load is
valid at what is known, from the invariant, because what is known reads the claim of the cell as
the cell; it is not known, because `top` reads that claim as `True`.

**What stays open.** The witness is a load, not a value: it is stuck on the empty heap. An
application of a value takes a pure step on every heap; the next file
(`Examples/ProgramLogic/Formula/PlainNotKnownCall.lean`) refutes the conversion for
one with a native postcondition. Applications of values with the postcondition `True` are not
settled by either witness.

In the table, "the plain one" is the plain weakest precondition.

| Statement | Here |
|---|---|
| the top knowledge is global | `global_top` |
| the claim of the cell | `cellClaim` |
| it is known from the cell, and runs to it | `cellClaim_known`, `cellClaim_run` |
| its invariant | `cellInv` |
| allocated at what is known, and at `top` | `cellInv_alloc`, `cellInv_alloc_top` |
| at what is known, the invariant gives the plain one of the load | `plain_of_cellInv` |
| the load is stuck on the empty heap | `load_stuck` |
| the invariant does not give the known claim of the load | `not_known_of_cellInv` |
| **the plain one at what is known does not give the known claim** | `not_known_of_plain` |
| the cell gives the known claim; it is inhabited | `known_of_cell`, `known_inhabited` |
| no negative elimination by the plain weakest precondition | `not_negative_elim_plain` |
| a wand between plain ones gives none between known claims | `not_known_wand_of_plain_wand` | -/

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

/-- The plain weakest precondition of the claim `c` at what is known. -/
abbrev plain (c : C) : Logic := claims.plain domain ∅ World.known c

/-- The top knowledge: every claim is `True`. -/
abbrev top : Know := fun _ => iprop(True)

/-- **The top knowledge is global**: it is the meet of nothing (`Lattice.generated_top`). -/
theorem global_top : Global top :=
  show Generated (claims.valid domain ∅) (fun _ => iprop(True)) from
    Lattice.pi_top_eq (PROP := Logic) (A := C) ▸ Lattice.generated_top

/-- The mask without the invariants of the rank `0` in the namespace of every local name. -/
abbrev hole : Mask := ⟨NSet.diff domain (nspace 0 NSet.univ), fun _ hk => hk.1⟩

/-- **The claim of the cell `x`**: the value `#()`, at the mask `hole`, with the native
postcondition `x ↦ #0`. -/
abbrev cellClaim (x : Loc) : C := Encoded.claim (L := level) hole hl(#()) fun _ => pt x hl_val(#0)

/-- **The invariant of the claim of the cell**: it holds the claim `cellClaim x` at the
knowledge. -/
abbrev cellInv (x : Loc) : Logic := (Encoded.call (L := level) (cellClaim x)).handle NSet.univ

/-- The claim of the load `!x`, at the full mask, with the postcondition `True`. -/
abbrev loadClaim (x : Loc) : C := Encoded.claim (L := level) full hl(!#x) fun _ => Encoded.fact True

variable (x : Loc)

/-- The postcondition of the claim of the cell is the points-to, at every knowledge. -/
theorem cellClaim_post (G : Know) (v : Val) :
    level.eval G ((cellClaim x).post v) = iprop(x ↦ hl_val(#0)) :=
  lift_repr (fits_pointsTo 0 x (some hl_val(#0)))

/-- **The claim of the cell is known from the cell**: it is a value, whose postcondition is the
cell. -/
theorem cellClaim_known : x ↦ hl_val(#0) ⊢ World.known (cellClaim x) := by
  refine Claims.known_intro (A := claims) (c := cellClaim x) fun G _ =>
    Entails.trans ?_ Claims.valid_of_wpPre
  change x ↦ hl_val(#0) ⊢ fupd domain (claims.dec G) hole.val hole.val
    (fupd domain (claims.dec G) hole.val hole.val (level.eval G ((cellClaim x).post hl_val(#()))))
  rw [cellClaim_post]
  exact fupd_intro.trans fupd_intro

/-- **The known claim of the cell runs to the cell**, at the mask `hole`. -/
theorem cellClaim_run :
    World.known (cellClaim x) ⊢
      fupd domain (claims.dec World.known) hole.val hole.val iprop(x ↦ hl_val(#0)) := by
  rw [← cellClaim_post x World.known hl_val(#())]
  exact (level.run _).trans (pwp_value_inv (v := hl_val(#())))

/-- **Allocate the invariant at what is known**, from the cell. -/
theorem cellInv_alloc :
    x ↦ hl_val(#0) ⊢ fupd domain (claims.dec World.known) domain domain (cellInv x) :=
  (cellClaim_known x).trans ((Encoded.call (cellClaim x)).inv_alloc World.known
    NSet.infinite_univ)

/-- **At what is known, the invariant gives the plain weakest precondition of the load**: open
it, run the known claim to get the cell, load, give the cell back as a known claim, close. -/
theorem plain_of_cellInv : cellInv x ⊢ plain (loadClaim x) := by
  change cellInv x ⊢ pwp domain (claims.dec World.known) ∅ ⊥ domain hl(!#x) (fun _ => iprop(⌜True⌝))
  iintro #H
  imod (Encoded.call (cellClaim x)).inv_acc World.known (sub _) $$ H with ⟨HC, Hclose⟩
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

/-- **At the top knowledge the invariant is free**: its body reads as `True`. -/
theorem cellInv_alloc_top : ⊢ fupd domain (claims.dec top) domain domain (cellInv x) :=
  true_intro.trans ((Encoded.call (cellClaim x)).inv_alloc top NSet.infinite_univ)

/-- **The load is stuck on the empty heap.** -/
theorem load_stuck : ¬Reducible (hl(!#x), (default : State)) := by
  rintro ⟨obs, e', σ', efs, hstep⟩
  have hsub : EctxLanguage.SubredexesAreValues hl(!#x) :=
    EctxItemLanguage.subredexes_are_values fun Ki e' heq => by
      cases Ki <;> cases heq <;> rfl
  cases EctxLanguage.baseStep_of_primStep hstep hsub with
  | loadS _ v _ hv =>
    have hempty : (default : State).get? x = none := by rfl
    rw [hempty] at hv
    contradiction

/-- **The invariant does not give the known claim of the load.** A known claim is valid at `top`,
where the invariant is free; on the empty heap the load is stuck. -/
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

/-- **The plain weakest precondition at what is known does not give the known claim**, for the
load `!x` with the postcondition `True`. -/
theorem not_known_of_plain : ¬(plain (loadClaim x) ⊢ World.known (loadClaim x)) :=
  fun h => not_known_of_cellInv x ((plain_of_cellInv x).trans h)

/-- **The cell gives the known claim of the load**: it pays for the load at every global
knowledge (`Claims.known_of_plain`). -/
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

/-- The cell of `cellState l v` holds `v`. -/
theorem heapOf_cellState_self (l : Loc) (v : Val) : heapOf (cellState l v) l = some (some v) :=
  heapOf_initHeap_one_self _ _ _

/-- **The known claim of the load is inhabited**: a valid initial resource owns a heap with the
cell `x` and the known claim. -/
theorem known_inhabited : ∃ b : Base, ✓ b ∧
    ((ownBase b : Logic) ⊢ stateInterp (cellState x hl_val(#0)) ∗ World.known (loadClaim x)) := by
  obtain ⟨b, hb, h⟩ := exists_heap_init_one (I := Ordinal.{0}) (GF := GF) (G := Unit)
    (heapOf_cellState_self x hl_val(#0))
  exact ⟨b, hb, h.trans (sep_mono_right (known_of_cell x))⟩

/-- **No negative elimination by the plain weakest precondition at what is known**: a proposition
that takes the known claim does not take the plain weakest precondition in general; at `P` the
known claim itself it would give `not_known_of_plain`. -/
theorem not_negative_elim_plain :
    ¬∀ P : Logic, (World.known (loadClaim x) -∗ P) ⊢ (plain (loadClaim x) -∗ P) := by
  intro h
  refine not_known_of_plain x ?_
  exact emp_sep.2.trans (wand_elim (show ⊢ plain (loadClaim x) -∗ World.known (loadClaim x) from
    (wand_intro emp_sep.1).trans (h _)))

/-- The claim of the no-op `(λ _, #()) #()`: the claim of a task. -/
abbrev skipClaim : C := task hl_val(λ _, #()) hl_val(#())

/-- The no-op is known. -/
theorem skip_known : ⊢ World.known skipClaim :=
  claims.known_intro_pure_step (S := domain) (c := skipClaim) (e' := hl(#()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    (fun _ _ => (pure_intro True.intro).trans
      (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(⌜True⌝))))

/-- **A wand between plain weakest preconditions does not give one between known claims**, even
when its input is known for free: a deposit of the wand needs a bridge at its output
(`Claims.deposit`), and a mixed introduction the validity of its output (`Claims.mixed_intro`). At
what is known the invariant gives such a wand from the no-op to the load. -/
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
