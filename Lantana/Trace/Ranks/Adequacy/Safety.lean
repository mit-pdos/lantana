/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Adequacy.Safety
public import Lantana.Trace.Ranks.Adequacy.Temporal

/-! # Adequacy: safety with a resource of a rank

`lwp_adequacy_temporal_safety` gives the temporal property of `lwp_adequacy_temporal` and safety
from one premise, and `lwp_adequacy_temporal_notStuck` the temporal property and that no thread is
ever stuck; each has a form `…_si_late` that asks for the state interpretation after it hands the
initial resources. Their premises are cases of those of the forms `…_at` of
`Lantana.Trace.Adequacy.Safety` (`premise_of_premiseAt`). The safety theorems at a world
(`lwp_adequacy_safety`, …) are the general ones (`lwp_adequacy_safety_gen`, …) at `IProp GF`.
See `docs/adequacy.md`, §5.5.
-/
@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]

/-- The premise of `lwp_adequacy_temporal_si_late`, with a postcondition of the initial thread `j`
that implies `Φ j`, gives `R` and safety on the same behaviors. -/
theorem lwp_adequacy_temporal_safety_si_late [Crash Expr State Event Val]
    {GF : WorldSig} [InvGS GF] {Idx : Type}
    [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R) (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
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
            |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
              (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) →
    R τ ∧ safetyIris j Φ τ := by
  intro hwp
  refine lwp_adequacy_temporal_safety_si_late_at (Ectx := Ectx)
    (PROP := IProp GF) σ tp G R hGR j Φ τ
    hbeh hfair hhold hpos hinit hj fun {_ _} => ?_
  iintro Hk Hcnt
  ihave H := hwp $$ Hk Hcnt
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    exact hΨ
  iframe Hs
  iapply mupd_mono (premise_of_premiseAt G fun P =>
    iprop(P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) $$ Hwp

/-- The premise of `lwp_adequacy_temporal`, with a postcondition of the initial thread `j` that
implies `Φ j`, gives `R` and safety on the same behaviors. -/
theorem lwp_adequacy_temporal_safety [Crash Expr State Event Val] {GF : WorldSig} [InvGS GF]
    {Idx : Type} [TemporalGpreS Idx Expr State Event GF]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R) (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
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
              |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
                (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
    R τ ∧ safetyIris j Φ τ := by
  refine lwp_adequacy_temporal_safety_si_late (Ectx := Ectx) (GF := GF) σ tp G R hGR j Φ τ hbeh
    hfair hhold hpos hinit hj fun {_ _} => ?_
  iintro Hk Hcnt
  ihave H := hwp
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    exact hΨ
  iframe Hs
  iapply Hwp $$ Hk Hcnt

/-- The premise of `lwp_adequacy_temporal_si_late` gives `R` and, on the same behaviors, that no
thread of the pool is ever stuck. -/
theorem lwp_adequacy_temporal_notStuck_si_late [Crash Expr State Event Val]
    {GF : WorldSig} [InvGS GF] {Idx : Type}
    [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (htp : tp ≠ []) :
    (∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ⊢@{IProp GF} ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
              (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) →
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ := by
  intro hwp
  obtain ⟨hR, hs⟩ := lwp_adequacy_temporal_safety_si_late (Ectx := Ectx) (GF := GF) σ tp G R hGR
    0 (fun _ _ => True) τ hbeh hfair hhold hpos hinit (List.length_pos_iff.mpr htp)
    fun {_ _} => by
      iintro Hk Hcnt
      ihave H := hwp $$ Hk Hcnt
      imod H with ⟨%SI, %fp, %Ψ, H⟩
      imodintro
      iexists SI, fp, Ψ
      isplit
      · ipureintro
        exact fun _ => pure_intro trivial
      · iexact H
  exact ⟨hR, TrProp.always_mono (fun _ h => h.1) τ hs⟩

/-- The premise of `lwp_adequacy_temporal` gives `R` and, on the same behaviors, that no thread of
the pool is ever stuck. -/
theorem lwp_adequacy_temporal_notStuck [Crash Expr State Event Val] {GF : WorldSig} [InvGS GF]
    {Idx : Type} [TemporalGpreS Idx Expr State Event GF]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (htp : tp ≠ [])
    (hwp : ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ⊢@{IProp GF} |={⊤}=>
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
                (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ := by
  refine lwp_adequacy_temporal_notStuck_si_late (Ectx := Ectx) (GF := GF) σ tp G R hGR τ hbeh
    hfair hhold hpos hinit htp fun {_ _} => ?_
  iintro Hk Hcnt
  ihave H := hwp
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  iframe Hs
  iapply Hwp $$ Hk Hcnt

/-! ## Safety at a world -/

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
