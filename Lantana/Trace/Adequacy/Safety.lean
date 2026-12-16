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
number of steps over `run_step` (`threadsRun_safety`). Its premise is `AdequacyPremise` with a
postcondition of `j` that implies `Φ j`. `lwp_adequacy_temporal_safety_gen` gives the temporal
property and safety from one premise, and `lwp_adequacy_temporal_notStuck_gen` the temporal
property and that no thread is ever stuck. The forms at a world are in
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

/-! ## Safety from the premise -/

section Adequacy
variable [Crash Expr State Event Val] {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig}
  {Nm K : Type _} [LogicG PROP GS Nm K] [SoundG PROP] {Idx : Type}
  [TemporalGpreS_gen Idx Expr State Event Lv GS] [Fairness.Assumptions Idx Expr State]

/-- If the premise gives postconditions whose postcondition for the initial thread `j` implies
`Φ j`, then on every fair behavior from the initial configuration on which the declared fairness
assumptions hold no thread is ever stuck, and `j`, once terminated, satisfies `Φ j`. -/
theorem lwp_adequacy_safety_gen {G : TrProp (EventCfg Expr State Event)} (σ : State)
    (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (h : AdequacyPremise σ tp G fun Ψ : ThreadId → Val → PROP => ∀ v, Ψ j v ⊢ ⌜Φ j v⌝) :
    safetyIris j Φ τ := by
  obtain ⟨n, τf⟩ := τ
  simp only at hpos
  subst hpos
  have hsafe : (∀ k, safeNow (Expr := Expr) (State := State) j Φ ⟨0 + k, τf⟩) →
      safetyIris j Φ ⟨0, τf⟩ :=
    TrProp.always_iff.mpr
  refine hsafe (h.run ⟨0, τf⟩ hbeh hfair hhold rfl hinit fun sched γ δ Ψ hΨ hr => ?_)
  have hrun : (|={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
      (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) ⊢
      |={⊤}=>m threadsRun (PROP := PROP) tp Ψ := by
    refine (mupd_mono ?_).trans mupd_trans
    iintro ⟨%s, %P, -, HP, Hwp⟩
    iapply (mupd_mono (lwps_threadsRun tp Ψ)).trans mupd_trans
    iapply Hwp $$ HP
  iintro HHT HM Hwp
  ihave Hwp := hrun $$ Hwp
  imod mupd_modelInterp_run (fairMeasure (γ 0)) (owitInvLbMonoFair_fairMeasure _)
    (fun f => δ f 0) ⊤ ⊤ [(σ, tp, (τf 0).events)] 0 σ tp [(0, ∅)] 0 ∅ ∅ ∅ tp.length _ _ hr.owit
    hr.fair $$ Hwp HHT HM with ⟨HT, HHT, %g', %v', %Ω', %W', %FW', %⟨-, hLb', hFLb'⟩, HM⟩
  have hfacts : FairRunAt τf sched γ δ [(σ, tp, (τf 0).events)] 0 Ω' W' FW' ∧ j < tp.length ∧
      ∀ v, Ψ j v ⊢ ⌜Φ j v⌝ :=
    ⟨⟨hr.schedule, hr.counters, hr.assumptions, hLb', hFLb', hr.hist⟩, hj, hΨ⟩
  iapply fupd_pure_forall
  iapply threadsRun_safety τf sched γ δ j Φ $$ %([(σ, tp, (τf 0).events)]) %0 %σ %tp %Ψ %_ %_
    %Ω' %W' %_ %hfacts
  iframe HHT HM HT

/-- The premise of `lwp_adequacy_safety_gen` gives `R` and safety on the same behaviors. -/
theorem lwp_adequacy_temporal_safety_gen (σ : State) (tp : ThreadPool Expr)
    (G : TrProp (EventCfg Expr State Event)) (R : TrProp (EventCfg Expr State Event))
    (hGR : G ⊆ R) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (h : AdequacyPremise σ tp G fun Ψ : ThreadId → Val → PROP => ∀ v, Ψ j v ⊢ ⌜Φ j v⌝) :
    R τ ∧ safetyIris j Φ τ :=
  ⟨lwp_adequacy_temporal_gen σ tp G R hGR τ hbeh hfair hhold hpos hinit h,
    lwp_adequacy_safety_gen σ tp j Φ τ hbeh hfair hhold hpos hinit hj h⟩

/-- The premise gives `R` and, on the same behaviors, that no thread of the pool is ever
stuck. -/
theorem lwp_adequacy_temporal_notStuck_gen {φ : (ThreadId → Val → PROP) → Prop} (σ : State)
    (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (htp : tp ≠ []) (h : AdequacyPremise σ tp G φ) :
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ :=
  ⟨lwp_adequacy_temporal_gen σ tp G R hGR τ hbeh hfair hhold hpos hinit h,
    TrProp.always_mono (fun _ h => h.1) τ
      (lwp_adequacy_safety_gen σ tp 0 (fun _ _ => True) τ hbeh hfair hhold hpos hinit
        (List.length_pos_iff.mpr htp) (h.mono fun _ _ _ => pure_intro trivial))⟩

end Adequacy

end Lantana
