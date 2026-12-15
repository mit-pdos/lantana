/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Ranks.Adequacy.Safety
public import Lantana.Trace.CrashRegistry.Basic
public import Lantana.ProgramLogic.Ranks.AtWorld

/-! # The trace layer at a world

The classes of the trace layer at a world `GF` (`TemporalGpreS Idx Expr State Event GF`,
`CrashRegistryG GF Tag`, `TemporalRegister Expr State Event GF`) and the specification of a
crash group (`CrashRegistry.Spec Expr State Event GF Tag s`), each the form at a world of the
general one (`TemporalGpreS_gen`, `CrashRegistry.Spec_gen`, …); their cameras are found at a
closed world and at a world with labels. The safety adequacy theorems at a world, `lwp_adequacy_safety`,
`lwp_adequacy_safety_si_late` and `lwp_adequacy_safety_dec_late`, are called with `(GF := W)`;
the general ones are `lwp_adequacy_safety_gen`, …. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open scoped Lantana.TrProp

universe u

/-- The cameras of the model, the registry and the history, before allocation, at a world. -/
abbrev TemporalGpreS (Idx : Type) (Expr State Event : Type) (GF : WorldSig.{u}) :=
  TemporalGpreS_gen Idx Expr State Event GF.I GF.G

/-- The cameras of a crash registry with tags `Tag`, at a world. -/
abbrev CrashRegistryG (GF : WorldSig.{u}) (Tag : Type) := CrashRegistryG_gen GF.G Tag

/-- The registry of temporal formulas is kept by the interpretation, at a world. -/
abbrev TemporalRegister (Expr State Event : Type) (GF : WorldSig.{u}) {Val Idx : Type}
    [Language Expr State Event Val] [Crash Expr State Event Val]
    [DecGS (IProp GF) (Label GF.I (GRes GF.G) GF.F GF.U)] [ModelGS Idx GF]
    [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
    [Fairness.Assumptions Idx Expr State] [TemporalInterp Expr State Event GF] : Prop :=
  TemporalRegister_gen Expr State Event (IProp GF)

/-- What a crash group fixes, at a world. -/
abbrev CrashRegistry.Spec (Expr State Event : Type) {Val : Type} (GF : WorldSig.{u})
    [Language Expr State Event Val] [Crash Expr State Event Val] {Idx : Type}
    [DecGS (IProp GF) (Label GF.I (GRes GF.G) GF.F GF.U)] [ModelGS Idx GF]
    [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
    [Fairness.Assumptions Idx Expr State] (Tag : Type) (s : GF.I) :=
  CrashRegistry.Spec_gen Expr State Event (IProp GF) Tag s

/-! ## Safety at a world -/

variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]

/-- `lwp_adequacy_safety_si_late_gen` at a world. -/
theorem lwp_adequacy_safety_si_late [Crash Expr State Event Val] {GF : WorldSig} [InvGS GF]
    {Idx : Type} [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length) :
    (∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ⊢@{IProp GF} ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) →
    safetyIris j Φ τ :=
  lwp_adequacy_safety_si_late_gen (Ectx := Ectx) (PROP := IProp GF) σ tp j Φ τ hbeh hfair hhold
    hpos hinit hj

/-- `lwp_adequacy_safety_gen` at a world. -/
theorem lwp_adequacy_safety [Crash Expr State Event Val] {GF : WorldSig} [InvGS GF]
    {Idx : Type} [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (hwp : ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ⊢@{IProp GF} |={⊤}=>
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) :
    safetyIris j Φ τ :=
  lwp_adequacy_safety_gen (Ectx := Ectx) (PROP := IProp GF) σ tp j Φ τ hbeh hfair hhold hpos
    hinit hj hwp

/-- `lwp_adequacy_safety_dec_late_gen` at a world: the invariant state of the world is
chosen after basic updates. -/
theorem lwp_adequacy_safety_dec_late [Crash Expr State Event Val] {GF : WorldSig} {Idx : Type}
    [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (hwp : ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ⊢@{IProp GF} |==> ∃ I : InvGS GF, letI := I; iprop(|={⊤}=>
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
    safetyIris j Φ τ := by
  refine lwp_adequacy_safety_dec_late_gen (Ectx := Ectx) (PROP := IProp GF) σ tp j Φ τ hbeh
    hfair hhold hpos hinit hj fun {_ _} => ?_
  ihave H := hwp
  imod H with ⟨%I, H⟩
  imodintro
  iexists @InvGS.toDecGS GF I
  iexact H

end Lantana

namespace Lantana.WorldSig.closedWith

universe u v

variable {G : Ghost.GSig.{max u v + 1}} {N : Type v}

instance temporalGpreS {Idx Expr State Event : Type}
    [h : Lantana.TemporalGpreS_gen Idx Expr State Event Ordinals.Ordinal.{max u v} G] :
    TemporalGpreS_gen Idx Expr State Event (closedWith.{u, v} G N).I
      (closedWith.{u, v} G N).G := h

instance crashRegistryG {Tag : Type} [h : Lantana.CrashRegistryG_gen G Tag] :
    Lantana.CrashRegistryG_gen (closedWith.{u, v} G N).G Tag := h

end Lantana.WorldSig.closedWith

namespace Lantana.WorldSig.withLabels

universe u

variable {G : Ghost.GSig.{u + 1}} {U : Type (u + 1) → Type (u + 1)}

instance temporalGpreS {Idx Expr State Event : Type}
    [h : Lantana.TemporalGpreS_gen Idx Expr State Event Ordinals.Ordinal.{u} G] :
    TemporalGpreS_gen Idx Expr State Event (withLabels G U).I (withLabels G U).G := h

instance crashRegistryG {Tag : Type} [h : Lantana.CrashRegistryG_gen G Tag] :
    Lantana.CrashRegistryG_gen (withLabels G U).G Tag := h

end Lantana.WorldSig.withLabels
