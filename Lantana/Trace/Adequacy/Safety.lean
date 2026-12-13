/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Adequacy.RunStep
public import Lantana.Trace.Adequacy.Temporal

/-! # Adequacy: safety

`lwp_adequacy_safety_gen`: on every fair behavior on which the declared fairness assumptions hold,
no thread of the pool is ever stuck, and a terminated initial thread `j` satisfies its
postcondition; the running threads are safe at every later position by an induction on the
number of steps over `run_step` (`threadsRun_safety`). `lwp_adequacy_temporal_safety_at` gives
the temporal property of `lwp_adequacy_temporal_at` and safety from one premise, and
`lwp_adequacy_temporal_notStuck_at` the temporal property and that no thread is ever stuck. Each
has a form `…_si_late_at` that asks for the state interpretation after it hands the initial
resources, as `lwp_adequacy_temporal_si_late_at`, and each a form `…_dec_late` that chooses the
decoder after basic updates. The forms with a resource of a rank are in
`Lantana.Trace.Ranks.Adequacy.Safety`. See `docs/adequacy.md`, §5.5.
-/
@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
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

section SafetyRun

variable [Crash Expr State Event Val] {Lv : Type _} {PROP : Type _} {GS : GSig}
  {Nm K : Type _} [LogicG PROP GS Nm K] {Idx : Type} [DecGS PROP K] [ModelGS_gen Idx GS]
  [L : LantanaGS_gen Expr State Event Val Lv PROP] [TemporalInterp_gen Expr State Event PROP]
  [Fairness.Assumptions Idx Expr State]

/-- The running threads are safe at every position from `n` on. -/
theorem threadsRun_safety (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId)
    (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat) (j : ThreadId)
    (Φ : ThreadId → Val → Prop) :
    ⊢ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (Ψ : ThreadId → Val → PROP) (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)),
      ⌜FairRunAt τf sched γ δ h n Ω W FW ∧ j < tp.length ∧ ∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ -∗
      historyTInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
        threadsRun (Ectx := Ectx) tp Ψ -∗
      ∀ k, |={⊤}=> ⌜safeNow (Expr := Expr) (State := State) j Φ ⟨n + k, τf⟩⌝ := by
  suffices H : ∀ k, ⊢ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
      (tp : ThreadPool Expr) (Ψ : ThreadId → Val → PROP) (g : List MEvent) (v : Nat)
      (Ω : Obligations) (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)),
      ⌜FairRunAt τf sched γ δ h n Ω W FW ∧ j < tp.length ∧ ∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ -∗
      historyTInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
        threadsRun (Ectx := Ectx) tp Ψ -∗
      |={⊤}=> ⌜safeNow (Expr := Expr) (State := State) j Φ ⟨n + k, τf⟩⌝ by
    iintro %h %n %σ %tp %Ψ %g %v %Ω %W %FW %hf HS %k
    iapply (H k) $$ %h %n %σ %tp %Ψ %g %v %Ω %W %FW %hf HS
  intro k
  induction k with
  | zero =>
    iintro %h %n %σ %tp %Ψ %g %v %Ω %W %FW %⟨hr, -, hΨ⟩ ⟨HH, HM, HT⟩
    icases persistent_entails_left (threadsRun_ifTermVal hΨ) $$ HT with ⟨HT, %hval⟩
    icases persistent_entails_left (historyTInterp_wf h n σ tp) $$ HH with
      ⟨HH, %⟨-, es, hlast⟩⟩
    have hnow := hr.hist n σ tp es hlast
    imod run_step hr $$ [HH HM HT] with H
    · iframe HH HM HT
    unfold runStepPost
    icases H with ⟨%σ', %tp', %es', %Ψ', %g', %v', %Ω', %W', %FW', %⟨-, -, hns, -⟩, -⟩
    imodintro
    ipureintro
    unfold safeNow TrProp.and TrProp.atomic
    refine ⟨hns, ?_⟩
    simp only [Trace.now, Nat.add_zero, hnow]
    exact hval
  | succ k ih =>
    iintro %h %n %σ %tp %Ψ %g %v %Ω %W %FW %⟨hr, hj, hΨ⟩ ⟨HH, HM, HT⟩
    imod run_step hr $$ [HH HM HT] with H
    · iframe HH HM HT
    unfold runStepPost
    icases H with ⟨%σ', %tp', %es', %Ψ', %g', %v', %Ω', %W', %FW',
      %⟨-, hr', -, hle, hΨ'⟩, HH, HM, HT⟩
    have hfacts : FairRunAt τf sched γ δ (h ++ [(σ', tp', es')]) (n + 1) Ω' W' FW' ∧
        j < tp'.length ∧ ∀ v, Ψ' j v ⊢ ⌜Φ j v⌝ :=
      ⟨hr', Nat.lt_of_lt_of_le hj hle, by rw [hΨ' j hj]; exact hΨ⟩
    rw [show n + (k + 1) = n + 1 + k by omega]
    iapply ih $$ %(h ++ [(σ', tp', es')]) %(n + 1) %σ' %tp' %Ψ' %g' %v' %Ω' %W' %FW' %hfacts
    iframe HH HM HT

end SafetyRun

/-- If the initial resources of `lwp_adequacy_temporal_si_late` give, by basic updates, a decoder,
and at it a state interpretation and `lWP`s for the initial threads whose postcondition for the
initial thread `j` implies `Φ j`, then on every fair behavior from the initial configuration on
which the declared fairness assumptions hold no thread is ever stuck, and `j`, once terminated,
satisfies `Φ j`. -/
theorem lwp_adequacy_safety_si_late_dec_late [Crash Expr State Event Val] {Lv : Type _}
    [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K] [SoundG PROP]
    {Idx : Type} [TemporalGpreS_gen Idx Expr State Event Lv GS]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length) :
    (∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ==∗
        ∃ D : DecGS PROP K, letI := D; iprop(|={⊤}=>
          ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
            (Ψ : ThreadId → Val → PROP),
            let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
              { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
            iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
              |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) →
    safetyIris j Φ τ := by
  intro hwp
  obtain ⟨n, τf⟩ := τ
  simp only at hpos hinit
  subst hpos
  obtain ⟨sched, γc, hsch, hγc⟩ := exists_fair_schedule_schedCounters hbeh hfair
  obtain ⟨δ, hδ⟩ := Fairness.Assumptions.exists_counters hhold
  have hh₀ : HistTrace [(σ, tp, (τf 0).events)] τf := by
    intro n' σ' tp' es' hn'
    cases n' with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hn'
      obtain ⟨rfl, rfl, rfl⟩ := hn'
      exact Prod.ext hinit rfl
    | succ n' => simp at hn'
  have hLb₀ : OWitInvLb (fairMeasure (γc 0)) ∅ ∅ := MapForall2.empty
  have hsafe : (∀ k, safeNow (Expr := Expr) (State := State) j Φ ⟨0 + k, τf⟩) →
      safetyIris j Φ ⟨0, τf⟩ :=
    TrProp.always_iff.mpr
  refine hsafe (fupd_soundness_emp_dec_late PROP ?_)
  imod adequacy_alloc_names (PROP := PROP) (Idx := Idx) σ tp (τf 0).events (Cfg.Crashed (tp, σ))
    with ⟨%γ, HM, Hk, Hcnt, Hhist, HR, HB⟩
  letI : ModelGS_gen Idx GS := ModelGS_gen.ofNames γ.1
  letI : TemporalGS_gen Expr State Event Lv GS := TemporalGS_gen.ofNames γ.2
  ihave H := hwp $$ Hk Hcnt
  imod H with ⟨%D, H⟩
  imodintro
  iexists D
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS_gen Expr State Event Val Lv PROP :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, Hs, Hwp⟩
  imod Hhist $$ %SI Hs with HH
  have hTI : regAuth (Expr := Expr) (State := State) (PROP := PROP) [] ∗
      regBase (Expr := Expr) (State := State) (Event := Event) 1 0 ⊢
      temporalInterp Expr State Event (PROP := PROP) := by
    rw [temporalInterp_reg]
    unfold regStateFull
    exact sep_mono (regStateWith_init _) (exists_intro 0)
  ihave HTI := hTI $$ [HR HB]
  · iframe HR HB
  have hrun : (|={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}) ⊢
      |={⊤}=>m threadsRun (Ectx := Ectx) (PROP := PROP) tp Ψ :=
    (mupd_mono (lwps_threadsRun tp Ψ)).trans mupd_trans
  ihave Hwp := hrun $$ Hwp
  ihave HHT : historyTInterp [(σ, tp, (τf 0).events)] 0 σ tp $$ [HH HTI]
  · unfold historyTInterp
    iframe HH HTI
  imod mupd_modelInterp_run (fairMeasure (γc 0)) (owitInvLbMonoFair_fairMeasure _)
    (fun f => δ f 0) ⊤ ⊤ [(σ, tp, (τf 0).events)] 0 σ tp [(0, ∅)] 0 ∅ ∅ ∅ tp.length _ _ hLb₀
    (fairInvLb_empty _)
    $$ Hwp HHT HM with ⟨HT, HHT, %g', %v', %Ω', %W', %FW', %⟨-, hLb', hFLb'⟩, HM⟩
  have hfacts : FairRunAt τf sched γc δ [(σ, tp, (τf 0).events)] 0 Ω' W' FW' ∧ j < tp.length ∧
      ∀ v, Ψ j v ⊢ ⌜Φ j v⌝ :=
    ⟨⟨hsch, hγc, hδ, hLb', hFLb', hh₀⟩, hj, hΨ⟩
  iapply fupd_pure_forall
  iapply threadsRun_safety τf sched γc δ j Φ $$ %([(σ, tp, (τf 0).events)]) %0 %σ %tp %Ψ %_ %_
    %Ω' %W' %_ %hfacts
  iframe HHT HM HT

/-- If the initial resources of `lwp_adequacy_temporal_si_late` give a state interpretation and
`lWP`s for the initial threads whose postcondition for the initial thread `j` implies `Φ j`, then on
every fair behavior from the initial configuration on which the declared fairness assumptions hold
no thread is ever stuck, and `j`, once terminated, satisfies `Φ j`. -/
theorem lwp_adequacy_safety_si_late_gen [Crash Expr State Event Val] {Lv : Type _} [Level Lv]
    {PROP : Type _} {GS : GSig} {Nm K : Type _}
    [LogicG PROP GS Nm K] [DecGS PROP K] [SoundG PROP]
    {Idx : Type} [TemporalGpreS_gen Idx Expr State Event Lv GS]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length) :
    (∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
        ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
          (Ψ : ThreadId → Val → PROP),
          let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) →
    safetyIris j Φ τ := by
  intro hwp
  refine lwp_adequacy_safety_si_late_dec_late (Ectx := Ectx) (PROP := PROP) σ tp j Φ τ hbeh hfair
    hhold hpos hinit hj fun {_ _} => ?_
  iintro Hk Hcnt
  imodintro
  iexists inferInstance
  iapply hwp $$ Hk Hcnt

/-- If the initial threads can be given, after basic updates that give a decoder, `lWP`s at it
whose postcondition for the initial thread `j` implies `Φ j`, as in
`lwp_adequacy_temporal_at_dec_late`, then on every fair behavior from the initial configuration
on which the declared fairness assumptions hold no thread is ever stuck, and `j`, once
terminated, satisfies `Φ j`. -/
theorem lwp_adequacy_safety_dec_late_gen [Crash Expr State Event Val] {Lv : Type _} [Level Lv]
    {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K] [SoundG PROP]
    {Idx : Type} [TemporalGpreS_gen Idx Expr State Event Lv GS]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (hwp : ∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} |==> ∃ D : DecGS PROP K, letI := D; iprop(|={⊤}=>
        ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
          (Ψ : ThreadId → Val → PROP),
          let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
    safetyIris j Φ τ := by
  refine lwp_adequacy_safety_si_late_dec_late (Ectx := Ectx) (PROP := PROP) σ tp j Φ τ hbeh hfair
    hhold hpos hinit hj fun {_ _} => ?_
  iintro Hk Hcnt
  ihave H := hwp
  imod H with ⟨%D, H⟩
  imodintro
  iexists D
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS_gen Expr State Event Val Lv PROP :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    exact hΨ
  iframe Hs
  iapply Hwp $$ Hk Hcnt

/-- If the initial threads can be given `lWP`s whose postcondition for the initial thread `j`
implies `Φ j`, as in `lwp_adequacy_temporal`, then on every fair behavior from the initial
configuration on which the declared fairness assumptions hold no thread is ever stuck, and `j`,
once terminated, satisfies `Φ j`. -/
theorem lwp_adequacy_safety_gen [Crash Expr State Event Val] {Lv : Type _} [Level Lv]
    {PROP : Type _} {GS : GSig} {Nm K : Type _}
    [LogicG PROP GS Nm K] [DecGS PROP K] [SoundG PROP]
    {Idx : Type} [TemporalGpreS_gen Idx Expr State Event Lv GS]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (hwp : ∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} |={⊤}=>
        ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
          (Ψ : ThreadId → Val → PROP),
          let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) :
    safetyIris j Φ τ := by
  refine lwp_adequacy_safety_dec_late_gen (Ectx := Ectx) (PROP := PROP) σ tp j Φ τ hbeh hfair hhold
    hpos hinit hj fun {_ _} => ?_
  iintro
  imodintro
  iexists inferInstance
  iapply hwp

/-- The premise of `lwp_adequacy_temporal_si_late_at_dec_late`, with a postcondition of the
initial thread `j` that implies `Φ j`, gives `R` and safety on the same behaviors. -/
theorem lwp_adequacy_temporal_safety_si_late_at_dec_late [Crash Expr State Event Val]
    {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _}
    [LogicG PROP GS Nm K] [SoundG PROP] {Idx : Type}
    [TemporalGpreS_gen Idx Expr State Event Lv GS] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R) (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length) :
    (∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ==∗
        ∃ D : DecGS PROP K, letI := D; iprop(|={⊤}=>
          ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
            (Ψ : ThreadId → Val → PROP),
            let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
              { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
            iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
              |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) →
    R τ ∧ safetyIris j Φ τ := by
  intro hwp
  refine ⟨lwp_adequacy_temporal_si_late_at_dec_late (Ectx := Ectx) (PROP := PROP) σ tp G R hGR τ
    hbeh hfair hhold hpos hinit ?_,
    lwp_adequacy_safety_si_late_dec_late (Ectx := Ectx) (PROP := PROP) σ tp j Φ τ hbeh hfair hhold
      hpos hinit hj ?_⟩
  · intro _ _
    iintro Hk Hcnt
    ihave H := hwp $$ Hk Hcnt
    imod H with ⟨%D, H⟩
    imodintro
    iexists D
    imod H with ⟨%SI, %fp, %Ψ, H⟩
    imodintro
    iexists SI, fp, Ψ
    icases H with ⟨-, H⟩
    iexact H
  · intro _ _
    iintro Hk Hcnt
    ihave H := hwp $$ Hk Hcnt
    imod H with ⟨%D, H⟩
    imodintro
    iexists D
    imod H with ⟨%SI, %fp, %Ψ, H⟩
    letI : LantanaGS_gen Expr State Event Val Lv PROP :=
      { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
    imodintro
    iexists SI, fp, Ψ
    isplit
    · icases H with ⟨%hΨ, -⟩
      ipureintro
      exact hΨ
    · icases H with ⟨-, Hs, H⟩
      iframe Hs
      imod H with ⟨%s, %P, -, HP, Hwp⟩
      iapply Hwp $$ HP

/-- The premise of `lwp_adequacy_temporal_si_late_at`, with a postcondition of the initial thread
`j` that implies `Φ j`, gives `R` and safety on the same behaviors. -/
theorem lwp_adequacy_temporal_safety_si_late_at [Crash Expr State Event Val]
    {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _}
    [LogicG PROP GS Nm K] [DecGS PROP K] [SoundG PROP] {Idx : Type}
    [TemporalGpreS_gen Idx Expr State Event Lv GS] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R) (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length) :
    (∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
        ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
          (Ψ : ThreadId → Val → PROP),
          let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
              (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) →
    R τ ∧ safetyIris j Φ τ := by
  intro hwp
  refine lwp_adequacy_temporal_safety_si_late_at_dec_late (Ectx := Ectx) (PROP := PROP) σ tp G R
    hGR j Φ τ hbeh hfair hhold hpos hinit hj fun {_ _} => ?_
  iintro Hk Hcnt
  imodintro
  iexists inferInstance
  iapply hwp $$ Hk Hcnt

/-- The premise of `lwp_adequacy_temporal_at_dec_late`, with a postcondition of the initial
thread `j` that implies `Φ j`, gives `R` and safety on the same behaviors. -/
theorem lwp_adequacy_temporal_safety_at_dec_late [Crash Expr State Event Val] {Lv : Type _}
    [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K] [SoundG PROP]
    {Idx : Type} [TemporalGpreS_gen Idx Expr State Event Lv GS]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R) (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (hwp : ∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} |==> ∃ D : DecGS PROP K, letI := D; iprop(|={⊤}=>
        ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
          (Ψ : ThreadId → Val → PROP),
          let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))))) :
    R τ ∧ safetyIris j Φ τ := by
  refine lwp_adequacy_temporal_safety_si_late_at_dec_late (Ectx := Ectx) (PROP := PROP) σ tp G R
    hGR j Φ τ hbeh hfair hhold hpos hinit hj fun {_ _} => ?_
  iintro Hk Hcnt
  ihave H := hwp
  imod H with ⟨%D, H⟩
  imodintro
  iexists D
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS_gen Expr State Event Val Lv PROP :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    exact hΨ
  iframe Hs
  iapply Hwp $$ Hk Hcnt

/-- The premise of `lwp_adequacy_temporal_at`, with a postcondition of the initial thread `j` that
implies `Φ j`, gives `R` and safety on the same behaviors. -/
theorem lwp_adequacy_temporal_safety_at [Crash Expr State Event Val] {Lv : Type _} [Level Lv]
    {PROP : Type _} {GS : GSig} {Nm K : Type _}
    [LogicG PROP GS Nm K] [DecGS PROP K] [SoundG PROP]
    {Idx : Type} [TemporalGpreS_gen Idx Expr State Event Lv GS]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R) (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (hwp : ∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} |={⊤}=>
        ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
          (Ψ : ThreadId → Val → PROP),
          let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
    R τ ∧ safetyIris j Φ τ := by
  refine lwp_adequacy_temporal_safety_at_dec_late (Ectx := Ectx) (PROP := PROP) σ tp G R hGR j Φ
    τ hbeh hfair hhold hpos hinit hj fun {_ _} => ?_
  iintro
  imodintro
  iexists inferInstance
  iapply hwp

/-- The premise of `lwp_adequacy_temporal_si_late_at_dec_late` gives `R` and, on the same
behaviors, that no thread of the pool is ever stuck. -/
theorem lwp_adequacy_temporal_notStuck_si_late_at_dec_late [Crash Expr State Event Val]
    {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _}
    [LogicG PROP GS Nm K] [SoundG PROP] {Idx : Type}
    [TemporalGpreS_gen Idx Expr State Event Lv GS] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (htp : tp ≠ []) :
    (∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ==∗
        ∃ D : DecGS PROP K, letI := D; iprop(|={⊤}=>
          ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
            (Ψ : ThreadId → Val → PROP),
            let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
              { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
            iprop(stateInterp σ [] tp ∗
              |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) →
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ := by
  intro hwp
  obtain ⟨hR, hs⟩ := lwp_adequacy_temporal_safety_si_late_at_dec_late (Ectx := Ectx)
    (PROP := PROP) σ tp G R hGR
    0 (fun _ _ => True) τ hbeh hfair hhold hpos hinit (List.length_pos_iff.mpr htp)
    fun {_ _} => by
      iintro Hk Hcnt
      ihave H := hwp $$ Hk Hcnt
      imod H with ⟨%D, H⟩
      imodintro
      iexists D
      imod H with ⟨%SI, %fp, %Ψ, H⟩
      imodintro
      iexists SI, fp, Ψ
      isplit
      · ipureintro
        exact fun _ => pure_intro trivial
      · iexact H
  exact ⟨hR, TrProp.always_mono (fun _ h => h.1) τ hs⟩

/-- The premise of `lwp_adequacy_temporal_si_late_at` gives `R` and, on the same behaviors, that
no thread of the pool is ever stuck. -/
theorem lwp_adequacy_temporal_notStuck_si_late_at [Crash Expr State Event Val]
    {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _}
    [LogicG PROP GS Nm K] [DecGS PROP K] [SoundG PROP] {Idx : Type}
    [TemporalGpreS_gen Idx Expr State Event Lv GS] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (htp : tp ≠ []) :
    (∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
        ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
          (Ψ : ThreadId → Val → PROP),
          let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
              (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) →
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ := by
  intro hwp
  refine lwp_adequacy_temporal_notStuck_si_late_at_dec_late (Ectx := Ectx) (PROP := PROP) σ tp G
    R hGR τ hbeh hfair hhold hpos hinit htp fun {_ _} => ?_
  iintro Hk Hcnt
  imodintro
  iexists inferInstance
  iapply hwp $$ Hk Hcnt

/-- The premise of `lwp_adequacy_temporal_at_dec_late` gives `R` and, on the same behaviors, that
no thread of the pool is ever stuck. -/
theorem lwp_adequacy_temporal_notStuck_at_dec_late [Crash Expr State Event Val] {Lv : Type _}
    [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K] [SoundG PROP]
    {Idx : Type} [TemporalGpreS_gen Idx Expr State Event Lv GS]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (htp : tp ≠ [])
    (hwp : ∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} |==> ∃ D : DecGS PROP K, letI := D; iprop(|={⊤}=>
        ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
          (Ψ : ThreadId → Val → PROP),
          let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))))) :
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ := by
  refine lwp_adequacy_temporal_notStuck_si_late_at_dec_late (Ectx := Ectx) (PROP := PROP) σ tp G
    R hGR τ hbeh hfair hhold hpos hinit htp fun {_ _} => ?_
  iintro Hk Hcnt
  ihave H := hwp
  imod H with ⟨%D, H⟩
  imodintro
  iexists D
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS_gen Expr State Event Val Lv PROP :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  iframe Hs
  iapply Hwp $$ Hk Hcnt

/-- The premise of `lwp_adequacy_temporal_at` gives `R` and, on the same behaviors, that no thread
of the pool is ever stuck. -/
theorem lwp_adequacy_temporal_notStuck_at [Crash Expr State Event Val] {Lv : Type _} [Level Lv]
    {PROP : Type _} {GS : GSig} {Nm K : Type _}
    [LogicG PROP GS Nm K] [DecGS PROP K] [SoundG PROP]
    {Idx : Type} [TemporalGpreS_gen Idx Expr State Event Lv GS]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (htp : tp ≠ [])
    (hwp : ∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} |={⊤}=>
        ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
          (Ψ : ThreadId → Val → PROP),
          let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ := by
  refine lwp_adequacy_temporal_notStuck_at_dec_late (Ectx := Ectx) (PROP := PROP) σ tp G R hGR τ
    hbeh hfair hhold hpos hinit htp fun {_ _} => ?_
  iintro
  imodintro
  iexists inferInstance
  iapply hwp

end Lantana
