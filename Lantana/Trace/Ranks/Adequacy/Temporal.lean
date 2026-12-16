/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Ranks.AtWorld
public import Lantana.Trace.Ranks.Guarantee

/-! # Adequacy (Theorem 1) at a world, with a resource of a rank

`lwp_adequacy_temporal`: if the initial resources give a resource of some rank that guarantees
`G` at its rank, every fair behavior from the initial configuration on which the declared
fairness assumptions hold satisfies `G`. `lwp_adequacy_temporal_si_late` asks for the state
interpretation after the pieces of the initial threads, and `lwp_adequacy_temporal_dec_late`
chooses the invariant state after basic updates. Each premise gives the premise of
`lwp_adequacy_temporal_gen` (`premise_of_premiseAt`, `AdequacyPremise.ofEarlySI`,
`AdequacyPremise.ofDec`). See `docs/adequacy.md`, §5.1.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
  [Crash Expr State Event Val] {GF : WorldSig} {Idx : Type}

/-- A resource that fits at the rank of its guarantee is a case of a resource of any rank. -/
theorem premise_of_premiseAt [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF]
    [Fairness.Assumptions Idx Expr State] (G : TrProp (EventCfg Expr State Event))
    (R : IProp GF → IProp GF) :
    iprop(∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗ R P.1) ⊢
      ∃ (s : GF.I) (P : IProp GF), (P ⊨ₜ[s] G) ∗ P ∗ R P :=
  exists_elim fun s => exists_elim fun P => exists_intro_trans s (exists_intro_trans P.1 .rfl)

variable [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-- If the initial resources give a state interpretation (asked after the initial pieces), a
resource that guarantees `G` and `lWP`s for the initial threads, every fair behavior from the
initial configuration on which the declared assumptions hold satisfies `R`. -/
theorem lwp_adequacy_temporal_si_late [InvGS GF]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) :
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
    R τ := by
  intro hwp
  refine lwp_adequacy_temporal_gen (PROP := IProp GF) σ tp G R hGR τ hbeh hfair hhold hpos hinit
    (φ := fun _ => True) (.ofDec fun {_ _} => ?_)
  iintro Hk Hcnt
  imod hwp $$ Hk Hcnt with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    trivial
  iframe Hs
  iapply mupd_mono (premise_of_premiseAt G fun P =>
    iprop(P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) $$ Hwp

/-- If the initial resources give, by basic updates, an invariant state, and at it a resource
that guarantees `G` and `lWP`s for the initial threads, every fair behavior from the initial
configuration on which the declared assumptions hold satisfies `R`. -/
theorem lwp_adequacy_temporal_dec_late
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ))
    (hwp : ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ⊢@{IProp GF} |==> ∃ I : InvGS GF, letI := I; iprop(|={⊤}=>
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
                (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))))) :
    R τ := by
  refine lwp_adequacy_temporal_gen (PROP := IProp GF) σ tp G R hGR τ hbeh hfair hhold hpos hinit
    (φ := fun _ => True) (.ofEarlySI fun {_ _} => ?_)
  imod hwp with ⟨%I, H⟩
  imodintro
  iexists @InvGS.toDecGS GF I
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    trivial
  iframe Hs
  iintro Hk Hcnt
  iapply mupd_mono (premise_of_premiseAt G fun P =>
    iprop(P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))
  iapply Hwp $$ Hk Hcnt

/-- If the initial resources give a resource that guarantees `G` and `lWP`s for the initial
threads, every fair behavior from the initial configuration on which the declared assumptions hold
satisfies `R`. -/
theorem lwp_adequacy_temporal [InvGS GF]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ))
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
    R τ := by
  refine lwp_adequacy_temporal_dec_late (GF := GF) σ tp G R hGR τ hbeh hfair hhold hpos hinit
    fun {_ _} => ?_
  imodintro
  iexists inferInstance
  iapply hwp

end Lantana
