/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormulaRun
public import Lantana.Trace.Adequacy.Alloc
public import Lantana.Trace.Adequacy.RunStep

/-! # Adequacy (Theorem 1)

`lwp_adequacy_temporal_gen`: under `AdequacyPremise G`, every fair behavior from the initial
configuration on which the declared fairness assumptions hold satisfies `G`. `lWP` is a running
system with the physical step (`physStep_lwp`), hence the one-step property at every level
(`sysStep_lwp`), run from a position by `lwp_adequacy_internal_at`. The premise asks for the
decoder after basic updates and for the state interpretation after the initial threads' pieces;
`AdequacyPremise.ofDec` and `AdequacyPremise.ofEarlySI` give it from the forms that ask for them
before. `AdequacyPremise.run` is the set-up that every adequacy theorem shares. The forms at a
world are in `Lantana.Trace.Ranks.Adequacy.Temporal`. See `docs/adequacy.md`, §5.1.
-/
@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open scoped Lantana.TrProp

/-- The ghost state a world must provide before the temporal layer is allocated: the model's,
the history's and the registry's. -/
class TemporalGpreS_gen (Idx : outParam Type) (Expr State Event : Type) (Lv : outParam (Type _))
    (GS : GSig) where
  [modelG : ModelGpreS_gen Idx GS]
  [histG : MonoListG_gen GS (HistEntry Expr State Event)]
  [regG : RegGpreS_gen Expr State Event Lv GS]

attribute [reducible, instance] TemporalGpreS_gen.modelG TemporalGpreS_gen.histG
  TemporalGpreS_gen.regG

section Lwp

variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
  [Crash Expr State Event Val] {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig}
  {Nm K : Type _} [LogicG PROP GS Nm K] {Idx : Type} [DecGS PROP K] [ModelGS_gen Idx GS]
  [L : LantanaGS_gen Expr State Event Val Lv PROP] [Fairness.Assumptions Idx Expr State]

/-- The running system of `lWP`: the registry state, the whole of its base and the running
threads of the pool, for some postconditions. -/
def sysLwp : SysT Expr State PROP :=
  sysOf fun _ _ tp => iprop((∃ m, regBase (Expr := Expr) (State := State) (Event := Event) 1 m) ∗
    ∃ Ψ : ThreadId → Val → PROP, threadsRun (Ectx := Ectx) tp Ψ)

/-- The history and temporal interpretation of the registry. -/
theorem historyTInterp_reg (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyTInterp (PROP := PROP) h n σ tp ⊣⊢
      historyInterp h n σ tp ∗ regState (Expr := Expr) (State := State) ∗
        ∃ m, regBase (Expr := Expr) (State := State) (Event := Event) 1 m :=
  .rfl

/-- **The physical step of `lWP`**: one step of the run, the registry carried inside the history
and temporal interpretation. -/
theorem physStep_lwp :
    ⊢ physStep (sysLwp (Expr := Expr) (State := State) (Event := Event) (Val := Val)
      (Ectx := Ectx) (PROP := PROP)) := by
  unfold physStep
  iintro !> %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %hr ⟨HI, MI, HS⟩
  unfold sysLwp sysOf
  icases HS with ⟨HR, HB, %Ψ, HT⟩
  ihave HH := (historyTInterp_reg h n σ tp).mpr $$ [HI HR HB]
  · iframe HI HR HB
  imod run_step hr $$ [HH MI HT] with H
  · iframe HH MI HT
  unfold runStepPost
  icases H with ⟨%σ', %tp', %es', %Ψ', %g', %v', %Ω', %W', %FW', %⟨hs, hr', -⟩, HH, MI, HT⟩
  icases (historyTInterp_reg _ _ _ _).mp $$ HH with ⟨HI, HR, HB⟩
  imodintro
  iexists σ', tp', es', g', v', Ω', W', FW'
  isplitr
  · ipureintro
    exact ⟨hs, hr'⟩
  dsimp only
  iframe HI MI HR HB
  iexists Ψ'
  iexact HT

/-- **The one-step property of `lWP`** at every level, from its physical step. -/
theorem sysStep_lwp (s : Lv) :
    ⊢ sysStep s
      (sysLwp (Expr := Expr) (State := State) (Event := Event) (Val := Val) (Ectx := Ectx)
        (PROP := PROP)) :=
  sysStep_sysOf physStep_lwp s

/-- The program logic from position `n` of a fair run: the user's model update gives a resource
`P`, of any rank, that guarantees `G` at some rank `s`, and the `lWP`s of the threads. -/
theorem lwp_adequacy_internal_at {h : List (HistEntry Expr State Event)} {n : Nat}
    {σ : State} {tp : ThreadPool Expr} (Ψ : ThreadId → Val → PROP) {g : List MEvent}
    {v : Nat} {Ω : Obligations} {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)}
    {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}
    (G : TrProp (EventCfg Expr State Event)) (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    historyTInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      (|={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
        (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) ⊢
      |={⊤}=> ⌜G ⟨n, τf⟩⌝ := by
  have hγ := owitInvLbMonoFair_fairMeasure (γ n)
  have hrun : (|={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}) ⊢
      |={⊤}=>m threadsRun (PROP := PROP) tp Ψ :=
    (mupd_mono (lwps_threadsRun tp Ψ)).trans mupd_trans
  iintro ⟨HH, MI, HW⟩
  imod mupd_modelInterp_run (fairMeasure (γ n)) hγ (fun f => δ f n) ⊤ ⊤ h n σ tp g v Ω W FW
    tp.length _ _ hr.owit hr.fair $$ HW HH MI
    with ⟨⟨%s, %P, #HG, HP, HW⟩, HH, %g₁, %v₁, %Ω₁, %W₁, %FW₁, %⟨-, hLb₁, hFLb₁⟩, MI⟩
  icases (historyTInterp_reg _ _ _ _).mp $$ HH with ⟨HI, HR⟩
  ihave ⟨#TF, HI, MI, HP⟩ := guarAt_elim_keep s P G h n σ tp _ _ Ω₁ W₁ FW₁ tp.length
    (Cfg.Crashed (tp, σ)) $$ HG [HI MI HP]
  · iframe HI MI HP
  ispecialize HW $$ HP
  ihave HW := hrun $$ HW
  ihave HH := (historyTInterp_reg h n σ tp).mpr $$ [HI HR]
  · iframe HI HR
  imod mupd_modelInterp_run (fairMeasure (γ n)) hγ (fun f => δ f n) ⊤ ⊤ h n σ tp _ _ Ω₁ W₁ FW₁
    tp.length _ _ hLb₁ hFLb₁ $$ HW HH MI
    with ⟨HT, HH, %g₂, %v₂, %Ω₂, %W₂, %FW₂, %⟨-, hLb₂, hFLb₂⟩, MI⟩
  icases (historyTInterp_reg _ _ _ _).mp $$ HH with ⟨HI, HR, HB⟩
  ihave #ST := sysStep_lwp (Expr := Expr) (State := State) (Event := Event) (Val := Val)
    (Ectx := Ectx) (PROP := PROP) s
  ihave #RD := (reads_sysOf s : ⊢ reads s
    (sysLwp (Expr := Expr) (State := State) (Event := Event) (Val := Val) (Ectx := Ectx)
      (PROP := PROP)))
  have hr₂ : FairRunAt τf sched γ δ h n Ω₂ W₂ FW₂ :=
    ⟨hr.schedule, hr.counters, hr.assumptions, hLb₂, hFLb₂, hr.hist⟩
  iapply record_elim_step (Std.le_refl _) hr₂ $$ [TF ST RD HI MI HR HB HT]
  unfold sysLwp sysOf
  dsimp only
  iframe TF ST RD HI MI HR HB
  iexists Ψ
  iexact HT

/-- A model update to `Q` gives a resource that guarantees the trivial property, as the premise
of the adequacy theorems asks. -/
theorem mupd_exists_guarAt_true (Q : PROP) :
    (|={⊤}=>m Q) ⊢ |={⊤}=>m ∃ (s : Lv) (P : PROP),
      (P ⊨ₜ[s] (⌜True⌝ₜ : TrProp (EventCfg Expr State Event))) ∗ P ∗ (P -∗ |={⊤}=>m Q) := by
  refine mupd_mono ?_
  iintro HQ
  iexists Level.zero, iprop(True)
  isplitr
  · iapply guarAt_true
  isplitr
  · ipureintro
    trivial
  iintro -
  iapply mupd_intro
  iexact HQ

end Lwp

/-- The pieces of the initial threads in the premise of the adequacy theorems, when no initial
thread is crashed. -/
theorem init_threads_of_not_crashed {Expr State Event Val : Type} [Language Expr State Event Val]
    [Crash Expr State Event Val] {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
    {Idx : Type} [ModelGS_gen Idx GS] {σ : State}
    {tp : ThreadPool Expr} (h : ∀ j, ¬ Cfg.Crashed (tp, σ) j) :
    ([∗list] j ∈ List.range tp.length,
        (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) ⊢@{PROP}
      [∗list] j ∈ List.range tp.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅ :=
  BigSepL.bigSepL_mono fun {_ j} _ => by
    iintro ⟨H, Hc⟩
    iframe Hc
    iapply H $$ %(h j)

/-! ## The premise -/

/-- The premise of the adequacy theorems: from the pieces of the initial threads and the counts,
basic updates give a decoder and, at it, a state interpretation, postconditions `Ψ` with `φ Ψ`,
and a model update to a resource `P` that guarantees `G` at some level and to the threads'
`lWP`s. The state interpretation is asked after the pieces, so that it may hold them, and the
decoder after basic updates, so that it may depend on the ghost names allocated before it.
Irreducible, so that an argument `.ofDec h` or `.ofEarlySI h` elaborates against it. -/
@[irreducible] def AdequacyPremise {Expr State Event Val Ectx : Type}
    [Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
    {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
    {Idx : Type} [TemporalGpreS_gen Idx Expr State Event Lv GS]
    [Fairness.Assumptions Idx Expr State] (σ : State) (tp : ThreadPool Expr)
    (G : TrProp (EventCfg Expr State Event)) (φ : (ThreadId → Val → PROP) → Prop) : Prop :=
  ∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
    ⊢@{PROP} ([∗list] j ∈ List.range tp.length,
        (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
      Fair.counts (fun (_ : Idx) => some 0) ==∗
      ∃ D : DecGS PROP K, letI := D; iprop(|={⊤}=>
        ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
          (Ψ : ThreadId → Val → PROP),
          let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜φ Ψ⌝ ∧ stateInterp σ [] tp ∗
            |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
              (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))

section Premise
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
  [Crash Expr State Event Val] {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig}
  {Nm K : Type _} [LogicG PROP GS Nm K] {Idx : Type}
  [TemporalGpreS_gen Idx Expr State Event Lv GS] [Fairness.Assumptions Idx Expr State]
  {σ : State} {tp : ThreadPool Expr} {G : TrProp (EventCfg Expr State Event)}
  {φ : (ThreadId → Val → PROP) → Prop}

theorem AdequacyPremise.mono {φ' : (ThreadId → Val → PROP) → Prop} (hφ : ∀ Ψ, φ Ψ → φ' Ψ)
    (h : AdequacyPremise σ tp G φ) : AdequacyPremise σ tp G φ' := by
  unfold AdequacyPremise at h ⊢
  intro _ _
  iintro Hk Hcnt
  imod h $$ Hk Hcnt with ⟨%D, H⟩
  imodintro
  iexists D
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS_gen Expr State Event Val Lv PROP :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, H⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    exact hφ Ψ hΨ
  iexact H

/-- The premise from its form at a decoder given before. -/
theorem AdequacyPremise.ofDec [DecGS PROP K] :
    (∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
        ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
          (Ψ : ThreadId → Val → PROP),
          let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜φ Ψ⌝ ∧ stateInterp σ [] tp ∗
            |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
              (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) →
    AdequacyPremise σ tp G φ := by
  unfold AdequacyPremise
  intro h _ _
  iintro Hk Hcnt
  imodintro
  iexists inferInstance
  iapply h $$ Hk Hcnt

/-- The premise from its form that asks for the state interpretation before the pieces of the
initial threads and the counts. -/
theorem AdequacyPremise.ofEarlySI
    (h : ∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS],
      ⊢@{PROP} |==> ∃ D : DecGS PROP K, letI := D; iprop(|={⊤}=>
        ∃ (SI : StateInterp_gen Expr State Event PROP) (forkPost : ThreadId → Val → PROP)
          (Ψ : ThreadId → Val → PROP),
          let _ : LantanaGS_gen Expr State Event Val Lv PROP :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(⌜φ Ψ⌝ ∧ stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))))) :
    AdequacyPremise σ tp G φ := by
  unfold AdequacyPremise
  intro _ _
  iintro Hk Hcnt
  imod h with ⟨%D, H⟩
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

/-- The set-up of the adequacy theorems: a fair schedule with its counters, the ghost names, and
what the premise gives at them. A pure fact that follows, at every such choice, from the initial
interpretations and the user's model update holds. -/
theorem AdequacyPremise.run [SoundG PROP] (h : AdequacyPremise σ tp G φ)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) {C : Prop} :
    (∀ [ModelGS_gen Idx GS] [DecGS PROP K] [LantanaGS_gen Expr State Event Val Lv PROP]
      (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat)
      (Ψ : ThreadId → Val → PROP), φ Ψ →
      FairRunAt τ.seq sched γ δ [(σ, tp, (τ.seq 0).events)] 0 ∅ ∅ ∅ →
      ⊢@{PROP} historyTInterp [(σ, tp, (τ.seq 0).events)] 0 σ tp -∗
          modelInterp [(0, ∅)] 0 ∅ ∅ ∅ 0 tp.length (Cfg.Crashed (tp, σ)) -∗
          (|={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
            (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) -∗
        |={⊤}=> ⌜C⌝) →
    C := by
  intro hC
  unfold AdequacyPremise at h
  obtain ⟨n, τf⟩ := τ
  simp only at hpos hinit hC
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
  have hFLb₀ : FairInvLb (fun f => δ f 0) ∅ := fairInvLb_empty _
  refine fupd_soundness_emp_dec_late PROP ?_
  imod adequacy_alloc_names (PROP := PROP) (Idx := Idx) σ tp (τf 0).events (Cfg.Crashed (tp, σ))
    with ⟨%γ, HM, Hk, Hcnt, Hhist, HR, HB⟩
  letI : ModelGS_gen Idx GS := ModelGS_gen.ofNames γ.1
  letI : TemporalGS_gen Expr State Event Lv GS := TemporalGS_gen.ofNames γ.2
  imod h $$ Hk Hcnt with ⟨%D, H⟩
  imodintro
  iexists D
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS_gen Expr State Event Val Lv PROP :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, Hs, Hwp⟩
  imod Hhist $$ %SI Hs with HH
  have hTI : regAuth (Expr := Expr) (State := State) (PROP := PROP) [] ⊢
      regState (Expr := Expr) (State := State) (PROP := PROP) :=
    regStateWith_init _
  ihave HTI := hTI $$ HR
  ihave HHT := (historyTInterp_reg [(σ, tp, (τf 0).events)] 0 σ tp).mpr $$ [HH HTI HB]
  · iframe HH HTI
    iexists 0
    iexact HB
  iapply hC sched γc δ Ψ hΨ ⟨hsch, hγc, hδ, hLb₀, hFLb₀, hh₀⟩ $$ HHT HM Hwp

end Premise

/-! ## Temporal adequacy -/

/-- On every fair behavior from the initial configuration on which the declared assumptions
hold, the premise gives `R`. -/
theorem lwp_adequacy_temporal_gen {Expr State Event Val Ectx : Type}
    [Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
    {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
    [SoundG PROP] {Idx : Type} [TemporalGpreS_gen Idx Expr State Event Lv GS]
    [Fairness.Assumptions Idx Expr State] {φ : (ThreadId → Val → PROP) → Prop}
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (h : AdequacyPremise σ tp G φ) : R τ := by
  obtain ⟨n, τf⟩ := τ
  simp only at hpos
  subst hpos
  refine hGR _ (h.run ⟨0, τf⟩ hbeh hfair hhold rfl hinit fun _ _ _ Ψ _ hr => ?_)
  iintro HH HM HW
  iapply lwp_adequacy_internal_at Ψ G hr
  iframe HH HM HW

end Lantana
