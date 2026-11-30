/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Adequacy.RunStep
public import Lantana.Trace.Adequacy.Temporal

/-! # Adequacy: safety

`lwp_adequacy_safety`: on every fair behavior on which the declared fairness assumptions hold,
no thread of the pool is ever stuck, and a terminated initial thread `j` satisfies its
postcondition. Its step-indexed reading `safetyIrisTrI` is a Löb induction over `run_step`
(`threadsRun_safety`). `lwp_adequacy_temporal_safety` gives the temporal property of
`lwp_adequacy_temporal` and safety from one premise, and `lwp_adequacy_temporal_notStuck` the
temporal property and that no thread is ever stuck. Each has a form `…_si_late` that asks for the
state interpretation after it hands the initial resources, as `lwp_adequacy_temporal_si_late`.
See `docs/adequacy.md`, §5.5.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Ordinals
open Iris.ProgramLogic (toVal Language EvContext)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]

/-- If thread `j` has terminated with the value `v`, then `Φ j v`. -/
def Cfg.IfTermVal (j : ThreadId) (Φ : ThreadId → Val → Prop) (ρ : Cfg Expr State) : Prop :=
  ∀ e v, ρ.1[j]? = some e → toVal e = some v → Φ j v

/-- The safety facts at the current position: no thread of the pool is stuck and a terminated
thread `j` satisfies `Φ j`. -/
def safeNow (j : ThreadId) (Φ : ThreadId → Val → Prop) : TrProp (EventCfg Expr State Event) :=
  TrProp.atomic (fun c => c.cfg.NotStuck) ∧ₜ
    TrProp.atomic (fun c => Cfg.IfTermVal (Val := Val) j Φ c.cfg)

/-- Iris-style safety: always, no thread of the pool is stuck and a terminated thread `j`
satisfies `Φ j`. -/
def safetyIris (j : ThreadId) (Φ : ThreadId → Val → Prop) : TrProp (EventCfg Expr State Event) :=
  □ₜ (TrProp.atomic (fun c => c.cfg.NotStuck) ∧ₜ
    TrProp.atomic (fun c => Cfg.IfTermVal (Val := Val) j Φ c.cfg))

section SafetyTrI

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

/-- The step-indexed reading of safety. -/
def safetyIrisTrI (j : ThreadId) (Φ : ThreadId → Val → Prop) : TrIProp Expr State Event GF :=
  TrIProp.always fun τ => iprop(⌜safeNow (Expr := Expr) (State := State) j Φ τ⌝)

/-- Satisfiability of the step-indexed reading gives safety. -/
theorem safetyIrisTrI_trProp (F : IProp GF) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event))
    (hs : (iPropSatLcAtFrame F ⊤).sat (safetyIrisTrI j Φ τ)) :
    safetyIris j Φ τ :=
  TrIProp.always_tr_always F _ (safeNow j Φ) (fun _ h => (iPropSatLcAtFrame F ⊤).elim h) τ hs

end SafetyTrI

section SafetyRun

variable [Crash Expr State Event Val] {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]
  [L : LantanaGS Expr State Event Val GF] [TemporalInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

/-- The running threads are safe from position `n` on. -/
theorem threadsRun_safety (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId)
    (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat) (j : ThreadId)
    (Φ : ThreadId → Val → Prop) :
    ⊢ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (Ψ : ThreadId → Val → IProp GF) (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)),
      ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
        Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
        OWitInvLb (fairMeasure (γ n)) Ω W ∧
        FairInvLb (fun f => δ f n) FW ∧ HistTrace h τf ∧ j < tp.length ∧
        ∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ -∗
      historyTInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
        threadsRun tp Ψ -∗
      safetyIrisTrI j Φ ⟨n, τf⟩ := by
  iloeb as IH
  iintro %h %n %σ %tp %Ψ %g %v %Ω %W %FW %⟨hsch, hcnt, hδ, hLb, hFLb, hh, hj, hΨ⟩
    ⟨HH, HM, HT⟩
  icases persistent_entails_left (threadsRun_ifTermVal hΨ) $$ HT with ⟨HT, %hval⟩
  icases persistent_entails_left (historyTInterp_wf h n σ tp) $$ HH with ⟨HH, %⟨-, es, hlast⟩⟩
  have hnow := hh n σ tp es hlast
  have hunf : TrIProp.alwaysPre (fun τ => iprop(⌜safeNow (Expr := Expr) (State := State) j Φ τ⌝))
      (safetyIrisTrI (GF := GF) j Φ) ⟨n, τf⟩ ⊢ safetyIrisTrI j Φ ⟨n, τf⟩ :=
    (TrIProp.always_unfold _ _).mpr
  iapply hunf
  unfold TrIProp.alwaysPre TrIProp.defer
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  imod Hclose with -
  imodintro
  imod run_step 0 hsch hcnt hδ hLb hFLb hh $$ [HH HM HT] with H
  · iframe HH HM HT
  imodintro
  iapply alc_wand $$ [] H
  iintro H
  unfold runStepPost
  imod H with ⟨%σ', %tp', %es', %Ψ', %g', %v', %Ω', %W', %FW',
    %⟨hLb', hFLb', hh', -, hns, hle, hΨ'⟩, -, HH, HM, HT⟩
  have hsafe : safeNow (Expr := Expr) (State := State) j Φ ⟨n, τf⟩ := by
    unfold safeNow TrProp.and TrProp.atomic
    refine ⟨hns, ?_⟩
    simp only [Trace.now, hnow]
    exact hval
  have hfacts : schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
      OWitInvLb (fairMeasure (γ (n + 1))) Ω' W' ∧
      FairInvLb (fun f => δ f (n + 1)) FW' ∧ HistTrace (h ++ [(σ', tp', es')]) τf ∧
      j < tp'.length ∧ ∀ v, Ψ' j v ⊢ ⌜Φ j v⌝ :=
    ⟨hsch, hcnt, hδ, hLb', hFLb', hh', Nat.lt_of_lt_of_le hj hle, by rw [hΨ' j hj]; exact hΨ⟩
  imodintro
  isplit
  · ipureintro
    exact hsafe
  · rw [show (⟨n, τf⟩ : Trace (EventCfg Expr State Event)).next = ⟨n + 1, τf⟩ from rfl]
    iapply IH $$ %(h ++ [(σ', tp', es')]) %(n + 1) %σ' %tp' %Ψ' %g' %v' %Ω' %W' %FW' %hfacts
    iframe HH HM HT

end SafetyRun

/-- **Safety adequacy, with the state interpretation asked late.** If the initial resources of
`lwp_adequacy_temporal_si_late` give a state interpretation and `lWP`s for the initial threads
whose postcondition for the initial thread `j` implies `Φ j`, then on every fair behavior from the
initial configuration on which the declared fairness assumptions hold no thread is ever stuck,
and `j`, once terminated, satisfies `Φ j`. -/
theorem lwp_adequacy_safety_si_late [Crash Expr State Event Val] {GF : BundledGFunctors}
    {Idx : Type} [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length) :
    (∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ∃ c : Fuel, ⊢@{IProp GF} £ₒ c -∗
        ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) →
    safetyIris j Φ τ := by
  intro hwp
  obtain ⟨n, τf⟩ := τ
  simp only at hpos hinit
  subst hpos
  obtain ⟨sched, γc, hsch, hγc⟩ := exists_fair_schedule_schedCounters hbeh hfair
  obtain ⟨δ, hδ⟩ := Fairness.Assumptions.exists_counters hhold
  obtain ⟨γ, hγ⟩ := iPropSat.sat_alloc
    (adequacy_alloc_names (GF := GF) σ tp (τf 0).events (Cfg.Crashed (tp, σ)))
  letI : ModelGS Idx GF := ModelGS.ofNames γ.1
  letI : TemporalGS Expr State Event GF := TemporalGS.ofNames γ.2
  obtain ⟨c, hc⟩ := hwp
  have hh₀ : HistTrace [(σ, tp, (τf 0).events)] τf := by
    intro n' σ' tp' es' hn'
    cases n' with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hn'
      obtain ⟨rfl, rfl, rfl⟩ := hn'
      exact Prod.ext hinit rfl
    | succ n' => simp at hn'
  have hLb₀ : OWitInvLb (fairMeasure (γc 0)) ∅ ∅ := mapForall2_empty
  refine safetyIrisTrI_trProp iprop(emp) j Φ ⟨0, τf⟩ (SatFUpd.fupd
    (S := iPropSatLcAtFrame (GF := GF) iprop(emp)) (E₁ := ⊤) (E₂ := ⊤) ?_)
  refine iPropSatLcAtFrame_sat.mpr (iPropSat.sat_bupd (iPropSat.mono ?_ hγ))
  iintro ⟨⟨%x, Hsup⟩, Hw, HE, HM, Hk, Hcnt, Hhist, HR⟩
  imod supply_alloc c $$ Hsup with ⟨Hsup, Hc⟩
  imodintro
  isplitl [Hsup]
  · iexists _
    iexact Hsup
  iframe Hw HE
  isplitl []
  · itrivial
  ihave H := hc $$ Hc Hk Hcnt
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, Hs, Hwp⟩
  imod Hhist $$ %SI Hs with HH
  have hTI : regAuth (Expr := Expr) (State := State) (GF := GF) [] ⊢
      temporalInterp Expr State Event (GF := GF) := by
    rw [temporalInterp_reg]
    exact regStateWith_init _
  ihave HTI := hTI $$ HR
  have hrun : (|={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}) ⊢
      |={⊤}=>m threadsRun (GF := GF) tp Ψ :=
    (mupd_mono (lwps_threadsRun tp Ψ)).trans mupd_trans
  ihave Hwp := hrun $$ Hwp
  ihave HHT : historyTInterp [(σ, tp, (τf 0).events)] 0 σ tp $$ [HH HTI]
  · unfold historyTInterp
    iframe HH HTI
  imod mupd_modelInterp_steps (fairMeasure (γc 0)) (owitInvLbMonoFair_fairMeasure _)
    (fun f => δ f 0) ⊤ ⊤ [(σ, tp, (τf 0).events)] 0 σ tp [(0, ∅)] 0 ∅ ∅ ∅ tp.length _ _ hLb₀
    (fairInvLb_empty _)
    $$ Hwp HHT HM with ⟨HT, HHT, %g', %v', %Ω', %W', %FW', %⟨-, hLb', hFLb'⟩, HM⟩
  have hfacts : schedule sched ⟨0, τf⟩ ∧ schedCounters sched γc ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
      OWitInvLb (fairMeasure (γc 0)) Ω' W' ∧
      FairInvLb (fun f => δ f 0) FW' ∧ HistTrace [(σ, tp, (τf 0).events)] τf ∧ j < tp.length ∧
      ∀ v, Ψ j v ⊢ ⌜Φ j v⌝ :=
    ⟨hsch, hγc, hδ, hLb', hFLb', hh₀, hj, hΨ⟩
  imodintro
  iapply threadsRun_safety τf sched γc δ j Φ $$ %([(σ, tp, (τf 0).events)]) %0 %σ %tp %Ψ %_ %_
    %Ω' %W' %_ %hfacts
  iframe HHT HM HT

/-- **Safety adequacy.** If the initial threads can be given `lWP`s whose postcondition for the
initial thread `j` implies `Φ j`, as in `lwp_adequacy_temporal`, then on every fair behavior from
the initial configuration on which the declared fairness assumptions hold no thread is ever stuck,
and `j`, once terminated, satisfies `Φ j`. -/
theorem lwp_adequacy_safety [Crash Expr State Event Val] {GF : BundledGFunctors}
    {Idx : Type} [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (hwp : ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ∃ c : Fuel, ⊢@{IProp GF} |={⊤}=>
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            (£ₒ c -∗
              ([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) :
    safetyIris j Φ τ := by
  refine lwp_adequacy_safety_si_late (Ectx := Ectx) (GF := GF) σ tp j Φ τ hbeh hfair hhold hpos
    hinit hj fun {_ _} => ?_
  obtain ⟨c, hc⟩ := hwp
  refine ⟨c, ?_⟩
  iintro Hc Hk Hcnt
  ihave H := hc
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
  iapply Hwp $$ Hc Hk Hcnt

/-- **The temporal property and safety from one premise, with the state interpretation asked
late.** The premise of `lwp_adequacy_temporal_si_late`, with a postcondition of the initial thread
`j` that implies `Φ j`, gives `R` and safety on the same behaviors. -/
theorem lwp_adequacy_temporal_safety_si_late [Crash Expr State Event Val]
    {GF : BundledGFunctors} {Idx : Type} [TemporalGpreS Idx Expr State Event GF]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrSpec Expr State Event GF)
    (R : TrProp (EventCfg Expr State Event)) (hGR : G.external ⊆ R) (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length) :
    (∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ∃ c : Fuel, ⊢@{IProp GF} £ₒ c -∗
        ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ G) ∗ P ∗
              (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) →
    R τ ∧ safetyIris j Φ τ := by
  intro hwp
  refine ⟨lwp_adequacy_temporal_si_late (Ectx := Ectx) (GF := GF) σ tp G R hGR τ hbeh hfair
    hhold hpos hinit ?_,
    lwp_adequacy_safety_si_late (Ectx := Ectx) (GF := GF) σ tp j Φ τ hbeh hfair hhold hpos hinit
      hj ?_⟩
  · intro _ _
    obtain ⟨c, hc⟩ := hwp
    refine ⟨c, ?_⟩
    iintro Hc Hk Hcnt
    ihave H := hc $$ Hc Hk Hcnt
    imod H with ⟨%SI, %fp, %Ψ, H⟩
    imodintro
    iexists SI, fp, Ψ
    icases H with ⟨-, H⟩
    iexact H
  · intro _ _
    obtain ⟨c, hc⟩ := hwp
    refine ⟨c, ?_⟩
    iintro Hc Hk Hcnt
    ihave H := hc $$ Hc Hk Hcnt
    imod H with ⟨%SI, %fp, %Ψ, H⟩
    letI : LantanaGS Expr State Event Val GF :=
      { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
    imodintro
    iexists SI, fp, Ψ
    isplit
    · icases H with ⟨%hΨ, -⟩
      ipureintro
      exact hΨ
    · icases H with ⟨-, Hs, H⟩
      iframe Hs
      imod H with ⟨%P, -, HP, Hwp⟩
      iapply Hwp $$ HP

/-- **The temporal property and safety from one premise.** The premise of
`lwp_adequacy_temporal`, with a postcondition of the initial thread `j` that implies `Φ j`, gives
`R` and safety on the same behaviors. -/
theorem lwp_adequacy_temporal_safety [Crash Expr State Event Val] {GF : BundledGFunctors}
    {Idx : Type} [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrSpec Expr State Event GF)
    (R : TrProp (EventCfg Expr State Event)) (hGR : G.external ⊆ R) (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (hwp : ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ∃ c : Fuel, ⊢@{IProp GF} |={⊤}=>
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            (£ₒ c -∗
              ([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ G) ∗ P ∗
                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
    R τ ∧ safetyIris j Φ τ := by
  refine lwp_adequacy_temporal_safety_si_late (Ectx := Ectx) σ tp G R hGR j Φ τ hbeh hfair hhold
    hpos hinit hj fun {_ _} => ?_
  obtain ⟨c, hc⟩ := hwp
  refine ⟨c, ?_⟩
  iintro Hc Hk Hcnt
  ihave H := hc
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
  iapply Hwp $$ Hc Hk Hcnt

/-- **The temporal property and progress from one premise, with the state interpretation asked
late.** The premise of `lwp_adequacy_temporal_si_late` gives `R` and, on the same behaviors, that
no thread of the pool is ever stuck; for a language without values this is all of safety. -/
theorem lwp_adequacy_temporal_notStuck_si_late [Crash Expr State Event Val]
    {GF : BundledGFunctors} {Idx : Type} [TemporalGpreS Idx Expr State Event GF]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrSpec Expr State Event GF)
    (R : TrProp (EventCfg Expr State Event)) (hGR : G.external ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (htp : tp ≠ []) :
    (∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ∃ c : Fuel, ⊢@{IProp GF} £ₒ c -∗
        ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ G) ∗ P ∗
              (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) →
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ := by
  intro hwp
  obtain ⟨hR, hs⟩ := lwp_adequacy_temporal_safety_si_late (Ectx := Ectx) σ tp G R hGR 0
    (fun _ _ => True) τ hbeh hfair hhold hpos hinit (List.length_pos_iff.mpr htp) fun {_ _} => by
      obtain ⟨c, hc⟩ := hwp
      refine ⟨c, ?_⟩
      iintro Hc Hk Hcnt
      ihave H := hc $$ Hc Hk Hcnt
      imod H with ⟨%SI, %fp, %Ψ, H⟩
      imodintro
      iexists SI, fp, Ψ
      isplit
      · ipureintro
        exact fun _ => pure_intro trivial
      · iexact H
  exact ⟨hR, TrProp.always_mono (fun _ h => h.1) τ hs⟩

/-- **The temporal property and progress from one premise.** The premise of
`lwp_adequacy_temporal` gives `R` and, on the same behaviors, that no thread of the pool is ever
stuck; for a language without values this is all of safety. -/
theorem lwp_adequacy_temporal_notStuck [Crash Expr State Event Val] {GF : BundledGFunctors}
    {Idx : Type} [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrSpec Expr State Event GF)
    (R : TrProp (EventCfg Expr State Event)) (hGR : G.external ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (htp : tp ≠ [])
    (hwp : ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ∃ c : Fuel, ⊢@{IProp GF} |={⊤}=>
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            (£ₒ c -∗
              ([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ G) ∗ P ∗
                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ := by
  refine lwp_adequacy_temporal_notStuck_si_late (Ectx := Ectx) σ tp G R hGR τ hbeh hfair hhold
    hpos hinit htp fun {_ _} => ?_
  obtain ⟨c, hc⟩ := hwp
  refine ⟨c, ?_⟩
  iintro Hc Hk Hcnt
  ihave H := hc
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  iframe Hs
  iapply Hwp $$ Hc Hk Hcnt

end Lantana
