/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.Events.Step
public import Lantana.Examples.Events.Run
public import Lantana.ProgramLogic.Formula.Standard
public import Lantana.ProgramLogic.Formula.TemporalRules
public import Lantana.ProgramLogic.Adequacy.Temporal
public import Lantana.ProofMode.Guarantee

/-! # A language whose steps emit events: the property and the end-to-end theorem

`rEvents`: always, the events so far are those the state determines. At any level, an always of
the code `True` guarantees it, by the rule `guarAt_stateEvents` (`guar_alwaysI_events`) or by the
class `StateEventsFact` and the inferred guarantee. The closed world is the standard core over
the cells of the model and of the trace layer of the counter, with nothing added (`Core`,
`level`, `theory`). `adequacy`: on every fairly scheduled behavior of the counter from the state
`0`, at every position, the events so far are those the state of that position determines.
See `docs/adequacy.md`, §2.1.

## Main statements
`rEvents`, `guar_alwaysI_events`, `guar_alwaysI_events_inferred`, `Core`, `level`, `theory`,
`adequacy` -/

@[expose] public noncomputable section

namespace Lantana.Events

open Iris Iris.BI Iris.ProofMode ORA NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Ordinals (Ordinal)
open scoped Ordinals.Ordinal Lantana.TrProp

/-- Always, the events so far are those the state determines: the guarantee, and the property
adequacy concludes. -/
def rEvents : TrProp (EventCfg Exp St Nat) :=
  □ₜ TrProp.stateEvents fun n es _ => es = eventsUpTo n

/-- The namespace of the always. -/
abbrev eventsN : Namespace := nroot.@"events"

/-! ## The guarantee -/

section Guarantee
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  {G : L.Know} {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El]
  [ModelIn Empty B] [TraceIn Exp St Nat B] {s t : Ordinal.{0}}

/-- `True` guarantees the atom: the state interpretation alone determines the events so far. -/
theorem guar_true_stateEvents :
    ⊢ L.guarAt G s iprop(⌜True⌝) (TrProp.stateEvents fun n es _ => es = eventsUpTo n) :=
  guarAt_stateEvents _ _ fun n es tp => by
    rw [stateInterp_eq]
    iintro ⟨%h, -⟩
    ipureintro
    exact h

/-- An always of `True` at the level `s` guarantees the property at a level above. -/
theorem guar_alwaysI_events (hst : s < t) :
    ⊢ L.guarAt G t (L.alwaysI s eventsN (Code.pure True)) rEvents :=
  Level.guar_alwaysI_valid hst fun _ => guar_true_stateEvents

/-- The state interpretation and `True` determine the events so far. -/
instance stateEventsFact_true :
    StateEventsFact (iprop(⌜True⌝) : iProp B GF)
      fun n es (_ : ThreadPool Exp) => es = eventsUpTo n where
  stateEvents_fact n es tp := by
    rw [stateInterp_eq]
    iintro ⟨%h, -⟩
    ipureintro
    exact h

/-- The guarantee of `guar_alwaysI_events`, inferred from the class `StateEventsFact`
(`stateEventsFact_true`). -/
theorem guar_alwaysI_events_inferred :
    ⊢ L.guarAt G (Rank.succ s) (L.alwaysI s eventsN (Code.pure True))
      (□ₜ TrProp.stateEvents fun n es _ => es = eventsUpTo n) :=
  IntoGuarAt.into_guar

end Guarantee

/-! ## The closed world -/

/-- The core of the closed base: the cells of the model, with no fairness assumption, and those of
the trace layer of the counter. -/
def Core : Type 2 := ModelR Empty × TraceR Exp St Nat

/-- Found in one step. -/
instance Core.instUCMRA : UCMRA Core := by unfold Core; infer_instance

/-- The cells of the model in the core. -/
instance Core.modelIn : ModelIn Empty Core := by unfold Core; infer_instance

/-- The cells of the trace layer in the core. -/
instance Core.traceIn : TraceIn Exp St Nat Core := by unfold Core; infer_instance

/-- The level of the closed world: the standard core at `Core`, with no resource, ghost
constructor, node or ask added, at the rank `ω`. -/
abbrev level :=
  Sig.levelOf Exp Empty Core (ULift Unit) (fun _ => ULift Unit) .none .none ω .none

/-- The theory of the closed world: the standard validities, with none added. -/
abbrev theory : Theory level :=
  Sig.theoryOf Exp Empty Core (ULift Unit) (fun _ => ULift Unit) .none .none ω .none .none

/-- The initial element of the closed base, the initial element of the cells of the model and of
the trace layer beside the unit, is initial under every bound, with the user's resource `emp`. -/
private theorem initial {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3}
    [InvIn GF U] (β : Bound Ordinal.{2}) (st : HistEntry Exp St Nat) :
    Initial (U := U) β (iprop(ownBaseIn (modelInit Empty 0) ∗ ownBaseIn (traceInit st) ∗ emp) :
      iProp (Sig.BaseOf Core (ULift Unit)) GF) := by
  let b : Sig.BaseOf Core (ULift Unit) := (((modelInit Empty 0, traceInit st) : Core), unit)
  have hv : ✓ b := ⟨⟨modelInit_valid Empty 0, traceInit_valid st⟩, unit_valid⟩
  obtain ⟨w, hw⟩ := initial_ownBase (U := U) (GF := GF) (β := β) hv
  have hpair : (ownBase b : iProp (Sig.BaseOf Core (ULift Unit)) GF) ⊢
      ownBaseIn (modelInit Empty 0) ∗ ownBaseIn (traceInit st) ∗ emp :=
    (ownOf_pair (c := Component.base) _ _).1.trans (sep_elim_left.trans
      ((ownOf_pair _ _).1.trans (sep_mono_right sep_emp.2)))
  exact ⟨w, sep_mono_left hpair w hw⟩

/-! ## The end-to-end theorem -/

/-- The events of the counter: on every behavior from the counter at the state `0` on which the
counter is fairly scheduled, at every position, the events so far are the numbers below the state
of that position that are not `2` modulo `3`. The events recorded at position `0` are
arbitrary. -/
theorem adequacy (τ : Trace (EventCfg Exp St Nat)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([.count], 0)) :
    ∀ k, Trace.events ⟨k, τ.seq⟩ =
      (List.range (τ.seq k).cfg.2).filter fun m => m % 3 ≠ 2 := by
  have h : rEvents τ := plwp_adequacy_temporal (Idx := Empty)
    (U := Form (Sig.nodesOf .none) (Sig.asksOf Exp Empty .none))
    (GF := Sig.GFOf Exp Empty .none .none fun _ => ULift Unit)
    (Rank.lt_succ_iff.2 (Rank.zero_le _)) (instLProgramRank.mono (Rank.zero_le _))
    (fun es => initial level.bound (0, [.count], es)) ?_
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩
  · intro k
    exact h k (hpos ▸ Nat.zero_le k)
  rw [initPieces, show List.range [Exp.count].length = [0] from rfl]
  iintro - HT -
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨-, HB⟩
  imodintro
  iexists level.dec theory.known, fun _ _ => iprop(True)
  isplitr
  · ipureintro
    exact ⟨inferInstance, fun _ _ => fits_true _⟩
  iapply NoStepIndex.fupd_intro
  isplitr
  · rw [stateInterp_eq]
    ipureintro
    rfl
  ihave HA := Level.alwaysI_alloc (L := level) (G := theory.known) (E := ⊤) Rank.zero eventsN
    (Code.pure True) $$ []
  · ipureintro
    trivial
  iapply mupd_wand $$ [HB] HA
  iintro #HA
  iexists Rank.succ Rank.zero, level.alwaysI Rank.zero eventsN (Code.pure True)
  isplitr
  · iapply guar_alwaysI_events (Rank.lt_succ _)
  iframe HA
  iintro -
  iapply mupd_intro
  iapply BigSepL.bigSepL_singleton.mpr
  iapply counter_spec $$ HB

end Lantana.Events
