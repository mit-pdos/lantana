/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Extensions.CrashRegistry.Basic
public import Lantana.ProgramLogic.Formula.Adequacy
public import Lantana.ToyMach.Init
public import Lantana.ToyMach.Sig

/-! # ToyMach: the start, adequacy and the closed signature

The start of the toy at a knowledge `G` (`toyStart G T`): a model update to a resource that
guarantees the trace property `T` at some level, and from that resource the power thread's
weakest precondition. `toy_adequacy` holds at every signature of the toy: when the halves of the
power mirror and of the events give the start at what the signature knows, every fair behavior
from the initial configuration on which the declared assumptions hold satisfies `T`, and no
thread is ever stuck on it; `toy_adequacy_of_strongFair` asks for strong fairness instead. The
closed signature `systemSig` adds the four cells of the eras' crash registries to the core. What
was sent needs no cell of its own: `sentVar` is a ghost variable of a list of numbers, whose cell
the system asks of `S.Base` by membership, and in `systemSig` that cell is the toy's cell of the
eras' queues (`ToyIn.eraQueue`). See `docs/toymach.md`, §4.

## Main statements
`toyStart`, `toy_adequacy`, `toy_adequacy_of_strongFair`, `SystemR`, `systemSig` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

/-! ## The start -/

/-- The start of the toy at the knowledge `G`: a model update to a resource `P` that guarantees
the trace property `T` at some level, and, from `P`, a model update to the power thread's weakest
precondition. -/
def toyStart {S : Sig} (G : S.Know) (T : TrProp (EventCfg Expr State Event)) : S.iProp :=
  S.mupdAt G ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp), S.guarAt G s P T ∗ P ∗
    (P -∗ S.mupdAt G ⊤ ⊤ (S.wpPower G 0)))

/-! ## Adequacy -/

/-- The initial element of the core of the base, that of the toy's ghost state beside those of
the model and of the trace layer, with the unit of the user's resources, is initial under the
bound, with the toy's ghost state as the user's resource. -/
private theorem initial (S : Sig) (st : HistEntry Expr State Event) :
    Initial (U := Form S.nodes S.asks) S.bound
      (iprop(ownBaseIn (modelInit Idx 0) ∗ ownBaseIn (traceInit st) ∗ ownBaseIn toyInit) :
        S.iProp) :=
  Standard.BaseOf.initial S.bound (c := ((toyInit, modelInit Idx 0, traceInit st) : Core))
    (by exact ⟨toyInit_valid, modelInit_valid Idx 0, traceInit_valid st⟩)
    ((ownOf_pair _ _).1.trans ((sep_mono_right (ownOf_pair _ _).1).trans
      (sep_comm.1.trans sep_assoc.1)))

/-- **Adequacy for the toy**, at every signature `S`: if the halves of the power mirror and of
the events give the start at what `S` knows, for the trace property `T`, then every fair behavior
from the initial configuration on which the declared assumptions hold satisfies `T`, and no thread
is ever stuck on it. -/
theorem toy_adequacy (S : Sig) (T : TrProp (EventCfg Expr State Event))
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ⊢@{S.iProp} powerVar 0 false -∗ eventsVar [] -∗ toyStart S.known T) :
    T τ ∧ noStuck τ := by
  refine S.theory.plwp_adequacy_temporal_notStuck (Idx := Idx) (Ψ := fun _ _ => iprop(True))
    S.lProgramRank (fun es => initial S (initState, initPool, es)) ?_ (List.cons_ne_nil _ _)
    ⟨hbeh, hfair, hhold, hpos, hinit⟩
  iintro HQ HT Hc
  icases ownBaseIn_toyInit $$ HQ with ⟨Hp, Hp', Hg, He, He', Hn, Ha, Hh⟩
  rw [initPieces, show List.range initPool.length = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨-, HD⟩
  imod stateInterp_init $$ [Hp Hg He Hn Ha Hh HD Hc] with Hs
  · iframe Hp Hg He Hn Ha Hh HD Hc
  imodintro
  iapply NoStepIndex.fupd_intro
  iframe Hs
  ihave Hwp := hwp $$ Hp' He'
  iunfold toyStart at Hwp
  imod Hwp with ⟨%s, %P, #HG, HP, Hwp⟩
  imodintro
  iexists s, P
  iframe HG HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  rw [show initPool = [Expr.power] from rfl]
  iapply BigSepL.bigSepL_singleton.mpr
  iapply Lantana.Formula.Theory.plwp_close S.theory
  iunfold Sig.wpPower at Hwp
  iunfold ToyMach.wpPower at Hwp
  iapply glwp_mono (fun v => nomatch v) $$ Hwp

/-- `toy_adequacy` under strong fairness of every action of the three families, in place of the
declared assumptions. -/
theorem toy_adequacy_of_strongFair (S : Sig) (T : TrProp (EventCfg Expr State Event))
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ⊢@{S.iProp} powerVar 0 false -∗ eventsVar [] -∗ toyStart S.known T) :
    T τ ∧ noStuck τ :=
  toy_adequacy S T τ hbeh hfair (hold_of_strongFair hv hp ha) hpos hinit hwp

/-! ## The closed signature -/

/-- The resources of the toy's system: the four cells of the eras' crash registries, the record of
the members, the children's records, the promises' records and the log, all in `Type`. -/
def SystemR : Type :=
  GenMap (GhostVarR (List CrashRegistry.Member)) × GenMap (GhostMapR Parent OblIds ParentMap) ×
    GenMap (GhostMapR OblId (Promise × Parent) OblMap) ×
    GenMap (MonoList (DiscreteO (OblId × Promise)))

/-- Found in one step. -/
instance SystemR.instUCMRA : UCMRA SystemR := by unfold SystemR; infer_instance

/-- The record of the members. -/
instance SystemR.members : Component (GenMap (GhostVarR (List CrashRegistry.Member))) SystemR := by
  unfold SystemR; infer_instance

/-- The children's records. -/
instance SystemR.kids : GhostMapIn Parent OblIds ParentMap SystemR := by
  unfold SystemR; infer_instance

/-- The promises' records. -/
instance SystemR.records : GhostMapIn OblId (Promise × Parent) OblMap SystemR := by
  unfold SystemR; infer_instance

/-- The log of the registered promises. -/
instance SystemR.log : Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) SystemR := by
  unfold SystemR; infer_instance

/-- The closed signature of the toy's system: the standard signature with the system's
resources. -/
abbrev systemSig : Sig := toySig (ExtRes := SystemR)

end Lantana.ToyMach
