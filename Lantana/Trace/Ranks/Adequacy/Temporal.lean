/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Adequacy.Temporal
public import Lantana.Trace.Ranks.Guarantee

/-! # Adequacy (Theorem 1) with a resource of a rank

`lwp_adequacy_temporal`: if the initial resources give a resource of some rank that guarantees
`G` at its rank, every fair behavior from the initial configuration on which the declared
fairness assumptions hold satisfies `G`; the premise is a case of the premise of
`lwp_adequacy_temporal_at` (`premise_of_premiseAt`). `lwp_adequacy_temporal_dec_late` chooses the
invariant state after basic updates, as `lwp_adequacy_temporal_at_dec_late` the decoder. See
`docs/adequacy.md`, §5.1.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open scoped Lantana.TrProp

section Lwp

variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
  [Crash Expr State Event Val] {GF : WorldSig} {Idx : Type} [InvGS GF]
  [ModelGS_gen Idx GF.G]
  [L : LantanaGS_gen Expr State Event Val GF.I (IProp GF)] [Fairness.Assumptions Idx Expr State]

/-- A resource that fits at the rank of its guarantee is a case of a resource of any rank. -/
theorem premise_of_premiseAt (G : TrProp (EventCfg Expr State Event)) (R : IProp GF → IProp GF) :
    iprop(∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗ R P.1) ⊢
      ∃ (s : GF.I) (P : IProp GF), (P ⊨ₜ[s] G) ∗ P ∗ R P :=
  exists_elim fun s => exists_elim fun P => exists_intro_trans s (exists_intro_trans P.1 .rfl)

/-- The program logic from position `n` of a fair run: the user's model update gives a resource
`P` of some rank that guarantees `G` and the `lWP`s of the threads. -/
theorem lwp_adequacy_internal {h : List (HistEntry Expr State Event)} {n : Nat}
    {σ : State} {tp : ThreadPool Expr} (Ψ : ThreadId → Val → IProp GF) {g : List MEvent}
    {v : Nat} {Ω : Obligations} {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)}
    {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}
    (G : TrProp (EventCfg Expr State Event)) (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    historyTInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      (|={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
        (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) ⊢
      |={⊤}=> ⌜G ⟨n, τf⟩⌝ :=
  (sep_mono_right (sep_mono_right (mupd_mono (premise_of_premiseAt G fun P =>
    iprop(P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))))).trans
    (lwp_adequacy_internal_at (Ectx := Ectx) Ψ G hr)

end Lwp

/-- If the initial resources give, by basic updates, an invariant state, and at it a state
interpretation (asked after the initial pieces), a resource that guarantees `G` and `lWP`s for
the initial threads, every fair behavior from the initial configuration on which the declared
assumptions hold satisfies `R`. -/
theorem lwp_adequacy_temporal_si_late_dec_late {Expr State Event Val Ectx : Type}
    [Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
    {GF : WorldSig} {Idx : Type}
    [TemporalGpreS_gen Idx Expr State Event GF.I GF.G] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) :
    (∀ [ModelGS_gen Idx GF.G] [TemporalGS_gen Expr State Event GF.I GF.G],
      ⊢@{IProp GF} ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ==∗
        ∃ I : InvGS GF, letI := I; iprop(|={⊤}=>
          ∃ (SI : StateInterp_gen Expr State Event (IProp GF))
            (forkPost : ThreadId → Val → IProp GF)
            (Ψ : ThreadId → Val → IProp GF),
            let _ : LantanaGS_gen Expr State Event Val GF.I (IProp GF) :=
              { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
            iprop(stateInterp σ [] tp ∗
              |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
                (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) →
    R τ := by
  intro hwp
  refine lwp_adequacy_temporal_si_late_at_dec_late (Ectx := Ectx)
    (PROP := IProp GF) σ tp G R hGR τ hbeh hfair
    hhold hpos hinit fun {_ _} => ?_
  iintro Hk Hcnt
  ihave H := hwp $$ Hk Hcnt
  imod H with ⟨%I, H⟩
  imodintro
  iexists @InvGS.toDecGS GF I
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS_gen Expr State Event Val GF.I (IProp GF) :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  iframe Hs
  iapply mupd_mono (premise_of_premiseAt G fun P =>
    iprop(P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) $$ Hwp

/-- If the initial resources give a state interpretation (asked after the initial pieces), a
resource that guarantees `G` and `lWP`s for the initial threads, every fair behavior from the
initial configuration on which the declared assumptions hold satisfies `R`. -/
theorem lwp_adequacy_temporal_si_late {Expr State Event Val Ectx : Type}
    [Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
    {GF : WorldSig} [InvGS GF] {Idx : Type}
    [TemporalGpreS_gen Idx Expr State Event GF.I GF.G] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) :
    (∀ [ModelGS_gen Idx GF.G] [TemporalGS_gen Expr State Event GF.I GF.G],
      ⊢@{IProp GF} ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
        ∃ (SI : StateInterp_gen Expr State Event (IProp GF)) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS_gen Expr State Event Val GF.I (IProp GF) :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
              (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) →
    R τ := by
  intro hwp
  refine lwp_adequacy_temporal_si_late_dec_late (Ectx := Ectx) (GF := GF) σ tp G R hGR τ hbeh
    hfair hhold hpos hinit fun {_ _} => ?_
  iintro Hk Hcnt
  imodintro
  iexists inferInstance
  iapply hwp $$ Hk Hcnt

/-- If the initial resources give, by basic updates, an invariant state, and at it a resource
that guarantees `G` and `lWP`s for the initial threads, every fair behavior from the initial
configuration on which the declared assumptions hold satisfies `R`. -/
theorem lwp_adequacy_temporal_dec_late {Expr State Event Val Ectx : Type}
    [Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
    {GF : WorldSig} {Idx : Type} [TemporalGpreS_gen Idx Expr State Event GF.I GF.G]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ))
    (hwp : ∀ [ModelGS_gen Idx GF.G] [TemporalGS_gen Expr State Event GF.I GF.G],
      ⊢@{IProp GF} |==> ∃ I : InvGS GF, letI := I; iprop(|={⊤}=>
        ∃ (SI : StateInterp_gen Expr State Event (IProp GF)) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS_gen Expr State Event Val GF.I (IProp GF) :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
                (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))))) :
    R τ := by
  refine lwp_adequacy_temporal_si_late_dec_late (Ectx := Ectx) (GF := GF) σ tp G R hGR τ hbeh
    hfair hhold hpos hinit fun {_ _} => ?_
  iintro Hk Hcnt
  ihave H := hwp
  imod H with ⟨%I, H⟩
  imodintro
  iexists I
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS_gen Expr State Event Val GF.I (IProp GF) :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  iframe Hs
  iapply Hwp $$ Hk Hcnt

/-- If the initial resources give a resource that guarantees `G` and `lWP`s for the initial
threads, every fair behavior from the initial configuration on which the declared assumptions hold
satisfies `R`. -/
theorem lwp_adequacy_temporal {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
    [EvContext Expr Ectx] [Crash Expr State Event Val] {GF : WorldSig} [InvGS GF]
    {Idx : Type} [TemporalGpreS_gen Idx Expr State Event GF.I GF.G]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ))
    (hwp : ∀ [ModelGS_gen Idx GF.G] [TemporalGS_gen Expr State Event GF.I GF.G],
      ⊢@{IProp GF} |={⊤}=>
        ∃ (SI : StateInterp_gen Expr State Event (IProp GF)) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS_gen Expr State Event Val GF.I (IProp GF) :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
                (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
    R τ := by
  refine lwp_adequacy_temporal_dec_late (Ectx := Ectx) (GF := GF) σ tp G R hGR τ hbeh hfair hhold
    hpos hinit fun {_ _} => ?_
  iintro
  imodintro
  iexists inferInstance
  iapply hwp

end Lantana
