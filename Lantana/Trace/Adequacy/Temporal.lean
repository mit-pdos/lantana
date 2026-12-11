/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormulaRun
public import Lantana.Trace.Adequacy.Alloc
public import Lantana.Trace.Adequacy.RunStep

/-! # Adequacy (Theorem 1)

`lwp_adequacy_temporal`: if the initial resources give a resource that guarantees `G`, every fair
behavior, a run with events, from the initial configuration on which the declared fairness
assumptions hold satisfies `G`. `lWP` is a running system with the physical step
(`physStep_lwp`), hence the one-step property at every rank (`sysStep_lwp`), run from a position
by `lwp_adequacy_internal_at`. The theorem is soundness of a pure goal, the ghost names
allocated inside the derivation, at the full domain `InvDomain.full`; its premise is stated at any
full domain (`[InvDomain GF] [FullDomain GF]`) and the model it is given.
`lwp_adequacy_temporal_si_late` asks for the state interpretation after it hands the initial
threads' pieces and the counts, so that the state interpretation may hold them. The forms `…_at`
take a resource of any rank with its guarantee at an explicit rank (`P ⊨ₜ[s] G`); the premise
with a resource of `IPropAt GF s` is a case of it (`premise_of_premiseAt`). See
`docs/adequacy.md`, §5.1.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open scoped Lantana.TrProp

/-- The ghost state a world must provide before the temporal layer is allocated: the model's,
the history's and the registry's. -/
class TemporalGpreS (Idx : outParam Type) (Expr State Event : Type) (GF : WorldSig) where
  [modelG : ModelGpreS Idx GF]
  [histG : MonoListG GF.G (HistEntry Expr State Event)]
  [regG : RegGpreS Expr State Event GF]

attribute [reducible, instance] TemporalGpreS.modelG TemporalGpreS.histG TemporalGpreS.regG

section Lwp

variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
  [Crash Expr State Event Val] {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF]
  [ModelGS Idx GF]
  [L : LantanaGS Expr State Event Val GF] [Fairness.Assumptions Idx Expr State]

/-- The running system of `lWP`: the registry state, the whole of its base and the running
threads of the pool, for some postconditions. -/
def sysLwp : SysT Expr State GF :=
  sysOf fun _ _ tp => iprop((∃ m, regBase (Expr := Expr) (State := State) (Event := Event) 1 m) ∗
    ∃ Ψ : ThreadId → Val → IProp GF, threadsRun (Ectx := Ectx) tp Ψ)

omit [InvDomain GF] in
/-- The history and temporal interpretation of the registry. -/
theorem historyTInterp_reg (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyTInterp (GF := GF) h n σ tp ⊣⊢
      historyInterp h n σ tp ∗ regState (Expr := Expr) (State := State) ∗
        ∃ m, regBase (Expr := Expr) (State := State) (Event := Event) 1 m :=
  .rfl

/-- **The physical step of `lWP`**: one step of the run, the registry carried inside the history
and temporal interpretation. -/
theorem physStep_lwp [FullDomain GF] :
    ⊢ physStep (sysLwp (Expr := Expr) (State := State) (Event := Event) (Val := Val)
      (Ectx := Ectx) (GF := GF)) := by
  unfold physStep
  iintro !> %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %hr ⟨HI, MI, HS⟩
  rw [← fupd_eq_full]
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

/-- **The one-step property of `lWP`** at every rank, from its physical step. -/
theorem sysStep_lwp [FullDomain GF] (s : GF.I) :
    ⊢ sysStep s
      (sysLwp (Expr := Expr) (State := State) (Event := Event) (Val := Val) (Ectx := Ectx)
        (GF := GF)) :=
  sysStep_sysOf physStep_lwp s

/-- The program logic from position `n` of a fair run: the user's model update gives a resource
`P`, of any rank, that guarantees `G` at some rank `s`, and the `lWP`s of the threads. -/
theorem lwp_adequacy_internal_at [FullDomain GF] {h : List (HistEntry Expr State Event)} {n : Nat}
    {σ : State} {tp : ThreadPool Expr} (Ψ : ThreadId → Val → IProp GF) {g : List MEvent}
    {v : Nat} {Ω : Obligations} {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)}
    {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}
    (G : TrProp (EventCfg Expr State Event)) (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    historyTInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      (|={⊤}=>m ∃ (s : GF.I) (P : IProp GF), (P ⊨ₜ[s] G) ∗ P ∗
        (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) ⊢
      |={⊤}=> ⌜G ⟨n, τf⟩⌝ := by
  have hγ := owitInvLbMonoFair_fairMeasure (γ n)
  have hrun : (|={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}) ⊢
      |={⊤}=>m threadsRun (GF := GF) tp Ψ :=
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
    (Ectx := Ectx) (GF := GF) s
  ihave #Rec := recordAt_elim $$ TF
  have hr₂ : FairRunAt τf sched γ δ h n Ω₂ W₂ FW₂ :=
    ⟨hr.schedule, hr.counters, hr.assumptions, hLb₂, hFLb₂, hr.hist⟩
  rw [fupd_eq_full]
  iapply record_elim_step Rank.le_rfl hr₂ $$ [Rec ST HI MI HR HB HT]
  iframe Rec ST HI MI
  unfold sysLwp sysOf
  dsimp only
  iframe HR HB
  iexists Ψ
  iexact HT

omit [InvDomain GF] in
/-- A resource that fits at the rank of its guarantee is a case of a resource of any rank. -/
theorem premise_of_premiseAt (G : TrProp (EventCfg Expr State Event)) (R : IProp GF → IProp GF) :
    iprop(∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗ R P.1) ⊢
      ∃ (s : GF.I) (P : IProp GF), (P ⊨ₜ[s] G) ∗ P ∗ R P :=
  exists_elim fun s => exists_elim fun P => exists_intro_trans s (exists_intro_trans P.1 .rfl)

/-- The program logic from position `n` of a fair run: the user's model update gives a resource
`P` of some rank that guarantees `G` and the `lWP`s of the threads. -/
theorem lwp_adequacy_internal [FullDomain GF] {h : List (HistEntry Expr State Event)} {n : Nat}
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

/-- The pieces of the initial threads in the premise of the adequacy theorems, when no initial
thread is crashed. -/
theorem init_threads_of_not_crashed {Expr State Event Val : Type} [Language Expr State Event Val]
    [Crash Expr State Event Val] {GF : WorldSig} {Idx : Type} [ModelGS Idx GF] {σ : State}
    {tp : ThreadPool Expr} (h : ∀ j, ¬ Cfg.Crashed (tp, σ) j) :
    ([∗list] j ∈ List.range tp.length,
        (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) ⊢@{IProp GF}
      [∗list] j ∈ List.range tp.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅ :=
  BigSepL.bigSepL_mono fun {_ j} _ => by
    iintro ⟨H, Hc⟩
    iframe Hc
    iapply H $$ %(h j)

/-- If the initial resources give a state interpretation (asked after the initial pieces), a
resource of any rank that guarantees `G` at some rank and `lWP`s for the initial threads, every
fair behavior from the initial configuration on which the declared assumptions hold satisfies
`R`. -/
theorem lwp_adequacy_temporal_si_late_at {Expr State Event Val Ectx : Type}
    [Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
    {GF : WorldSig} [InvGS GF] {Idx : Type}
    [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) :
    (∀ [InvDomain GF] [FullDomain GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ⊢@{IProp GF} ([∗list] j ∈ List.range tp.length,
          (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
        Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            |={⊤}=>m ∃ (s : GF.I) (P : IProp GF), (P ⊨ₜ[s] G) ∗ P ∗
              (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))) →
    R τ := by
  intro hwp
  apply hGR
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
  have hFLb₀ : FairInvLb (fun f => δ f 0) ∅ := fairInvLb_empty _
  letI : InvDomain GF := InvDomain.full
  refine fupd_soundness_emp GF ?_
  imod adequacy_alloc_names (GF := GF) (Idx := Idx) σ tp (τf 0).events (Cfg.Crashed (tp, σ))
    with ⟨%γ, HM, Hk, Hcnt, Hhist, HR, HB⟩
  letI : ModelGS Idx GF := ModelGS.ofNames γ.1
  letI : TemporalGS Expr State Event GF := TemporalGS.ofNames γ.2
  ihave H := hwp $$ Hk Hcnt
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imod Hhist $$ %SI Hs with HH
  have hTI : regAuth (Expr := Expr) (State := State) (GF := GF) [] ⊢
      regState (Expr := Expr) (State := State) (GF := GF) :=
    regStateWith_init _
  ihave HTI := hTI $$ HR
  ihave HHT := (historyTInterp_reg [(σ, tp, (τf 0).events)] 0 σ tp).mpr $$ [HH HTI HB]
  · iframe HH HTI
    iexists 0
    iexact HB
  iapply lwp_adequacy_internal_at (Ectx := Ectx) Ψ G ⟨hsch, hγc, hδ, hLb₀, hFLb₀, hh₀⟩
  iframe HHT HM Hwp

/-- If the initial resources give a state interpretation (asked after the initial pieces), a
resource that guarantees `G` and `lWP`s for the initial threads, every fair behavior from the
initial configuration on which the declared assumptions hold satisfies `R`. -/
theorem lwp_adequacy_temporal_si_late {Expr State Event Val Ectx : Type}
    [Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
    {GF : WorldSig} [InvGS GF] {Idx : Type}
    [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) :
    (∀ [InvDomain GF] [FullDomain GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF],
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
  refine lwp_adequacy_temporal_si_late_at (Ectx := Ectx) (GF := GF) σ tp G R hGR τ hbeh hfair
    hhold hpos hinit fun {_ _ _ _} => ?_
  iintro Hk Hcnt
  ihave H := hwp $$ Hk Hcnt
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  iframe Hs
  iapply mupd_mono (premise_of_premiseAt G fun P =>
    iprop(P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) $$ Hwp

/-- If the initial resources give a resource of any rank that guarantees `G` at some rank and
`lWP`s for the initial threads, every fair behavior from the initial configuration on which the
declared assumptions hold satisfies `R`. -/
theorem lwp_adequacy_temporal_at {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
    [EvContext Expr Ectx] [Crash Expr State Event Val] {GF : WorldSig} [InvGS GF]
    {Idx : Type} [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ))
    (hwp : ∀ [InvDomain GF] [FullDomain GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF],
      ⊢@{IProp GF} |={⊤}=>
        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
          (Ψ : ThreadId → Val → IProp GF),
          let _ : LantanaGS Expr State Event Val GF :=
            { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
          iprop(stateInterp σ [] tp ∗
            (([∗list] j ∈ List.range tp.length,
                (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) -∗
              Fair.counts (fun (_ : Idx) => some 0) -∗
              |={⊤}=>m ∃ (s : GF.I) (P : IProp GF), (P ⊨ₜ[s] G) ∗ P ∗
                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
    R τ := by
  refine lwp_adequacy_temporal_si_late_at (Ectx := Ectx) (GF := GF) σ tp G R hGR τ hbeh hfair hhold
    hpos hinit fun {_ _ _ _} => ?_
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

/-- If the initial resources give a resource that guarantees `G` and `lWP`s for the initial
threads, every fair behavior from the initial configuration on which the declared assumptions hold
satisfies `R`. -/
theorem lwp_adequacy_temporal {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
    [EvContext Expr Ectx] [Crash Expr State Event Val] {GF : WorldSig} [InvGS GF]
    {Idx : Type} [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ))
    (hwp : ∀ [InvDomain GF] [FullDomain GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF],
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
  refine lwp_adequacy_temporal_si_late (Ectx := Ectx) (GF := GF) σ tp G R hGR τ hbeh hfair hhold
    hpos hinit fun {_ _ _ _} => ?_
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

end Lantana
