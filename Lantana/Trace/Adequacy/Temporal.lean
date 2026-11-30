/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormulaRun
public import Lantana.Trace.Adequacy.Alloc
public import Lantana.Trace.Adequacy.RunStep

/-! # Adequacy (Theorem 1)

`lwp_adequacy_temporal`: if the initial resources guarantee `G`, every fair behavior, a run with
events, from the initial configuration on which the declared fairness assumptions hold satisfies
the trace reading of `G`. `lWP` is a running system with the one-step property (`sysStep_lwp`),
run from a position by `lwp_adequacy_internal`. `lwp_adequacy_temporal_si_late` asks for the
state interpretation after it hands the initial credits, the initial threads' pieces and the
counts, so that the state interpretation may hold them.
See `docs/adequacy.md`, §5.1.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Ordinals
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open scoped Lantana.TrSpec Lantana.TrProp

/-- The ghost state a world must provide before the temporal layer is allocated: the model's,
the history's and the registry's. -/
class TemporalGpreS (Idx : outParam Type) (Expr State Event : Type) (GF : BundledGFunctors) where
  [modelG : ModelGpreS Idx GF]
  [histG : MonoListG GF (HistEntry Expr State Event)]
  [regG : RegGpreS Expr State Event GF]

attribute [reducible, instance] TemporalGpreS.modelG TemporalGpreS.histG TemporalGpreS.regG

section Lwp

variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
  [Crash Expr State Event Val] {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]
  [L : LantanaGS Expr State Event Val GF] [Fairness.Assumptions Idx Expr State]

/-- The running system of `lWP`: the registry state and the running threads of the pool, for
some postconditions. -/
def sysLwp (_ : Nat) (_ : State) (tp : ThreadPool Expr) : IProp GF :=
  iprop(regState (Expr := Expr) (State := State) ∗
    ∃ Ψ : ThreadId → Val → IProp GF, threadsRun tp Ψ)

/-- The history and temporal interpretation of the registry. -/
theorem historyTInterp_reg (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyTInterp (GF := GF) h n σ tp ⊣⊢
      historyInterp h n σ tp ∗ regState (Expr := Expr) (State := State) :=
  .rfl

/-- **The one-step property of `lWP`**: the check of the registry, then one step of the run. -/
theorem sysStep_lwp :
    ⊢ sysStep
      (sysLwp (Expr := Expr) (State := State) (Event := Event) (Val := Val) (GF := GF)) := by
  rw [sysStep_eq]
  unfold sysStepPre
  iintro !> %c %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %⟨hsch, hcnt, hδ, hLb, hFLb, hh⟩
    ⟨HI, MI, HS⟩
  unfold sysLwp
  icases HS with ⟨HR, %Ψ, HT⟩
  imod reg_check n h σ tp g v Ω W FW $$ HR HI MI with ⟨HR, HI, MI, %l, #B⟩
  have hb : bundle (Expr := Expr) (State := State) (GF := GF) l n ⊢ bundlePre recordTrI l n := by
    rw [bundle_eq]
  ihave #B' := hb $$ B
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists l
  isplitl []
  · iexact B'
  inext
  imod Hclose with -
  imodintro
  ihave HH := (historyTInterp_reg h n σ tp).mpr $$ [HI HR]
  · iframe HI HR
  imod run_step c hsch hcnt hδ hLb hFLb hh $$ [HH MI HT] with H
  · iframe HH MI HT
  imodintro
  iapply alc_wand $$ [] H
  iintro H
  unfold runStepPost
  imod H with ⟨%σ', %tp', %es', %Ψ', %g', %v', %Ω', %W', %FW', %⟨h₃, hF₃, h₄, h₅, -⟩, Hc, HH, MI,
    HT⟩
  icases (historyTInterp_reg _ _ _ _).mp $$ HH with ⟨HI, HR⟩
  imodintro
  iexists σ', tp', es', g', v', Ω', W', FW'
  isplitr
  · ipureintro
    exact ⟨h₃, hF₃, h₄, h₅⟩
  iframe Hc HI MI HR
  iexists Ψ'
  iexact HT

/-- The program logic from position `n`, with fairness witnesses above the counters `δ` of the
declared assumptions: the user's model update gives a resource `P` that guarantees `G` and the
`lWP`s of the threads. -/
theorem lwp_adequacy_internal {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State}
    {tp : ThreadPool Expr} (Ψ : ThreadId → Val → IProp GF) {g : List MEvent} {v : Nat}
    {Ω : Obligations} {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)}
    {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}
    (G : TrSpec Expr State Event GF) (hsch : schedule sched ⟨0, τf⟩)
    (hcnt : schedCounters sched γ ⟨0, τf⟩)
    (hδ : Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩))
    (hLb : OWitInvLb (fairMeasure (γ n)) Ω W) (hFLb : FairInvLb (fun f => δ f n) FW)
    (hh : HistTrace h τf) :
    historyTInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      (|={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ G) ∗ P ∗
        (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) ⊢
      |={⊤,∅}=> alc iprop(|={∅,⊤}=> G.internal ⟨n, τf⟩) := by
  have hγ := owitInvLbMonoFair_fairMeasure (γ n)
  have hrun : (|={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}) ⊢
      |={⊤}=>m threadsRun (GF := GF) tp Ψ :=
    (mupd_mono (lwps_threadsRun tp Ψ)).trans mupd_trans
  ihave #ST := sysStep_lwp (Expr := Expr) (State := State) (Event := Event) (Val := Val) (GF := GF)
  iintro ⟨HH, MI, HW⟩
  imod mupd_modelInterp_steps (fairMeasure (γ n)) hγ (fun f => δ f n) ⊤ ⊤ h n σ tp g v Ω W FW
    tp.length _ _ hLb hFLb $$ HW HH MI
    with ⟨⟨%P, #HG, HP, HW⟩, HH, %g₁, %v₁, %Ω₁, %W₁, %FW₁, %⟨-, hLb₁, hFLb₁⟩, MI⟩
  icases (historyTInterp_reg _ _ _ _).mp $$ HH with ⟨HI, HR⟩
  icases persistent_entails_left
    (wand_elim (guar_elim P G h n σ tp _ _ Ω₁ W₁ FW₁ tp.length (Cfg.Crashed (tp, σ)))) $$
    [HI MI HP] with ⟨⟨-, HI, MI, HP⟩, #TF⟩
  · isplitl []
    · iexact HG
    · iframe HI MI HP
  ispecialize HW $$ HP
  ihave HW := hrun $$ HW
  ihave HH := (historyTInterp_reg h n σ tp).mpr $$ [HI HR]
  · iframe HI HR
  imod mupd_modelInterp_steps (fairMeasure (γ n)) hγ (fun f => δ f n) ⊤ ⊤ h n σ tp _ _ Ω₁ W₁ FW₁
    tp.length _ _ hLb₁ hFLb₁ $$ HW HH MI
    with ⟨HT, HH, %g₂, %v₂, %Ω₂, %W₂, %FW₂, %⟨-, hLb₂, hFLb₂⟩, MI⟩
  icases (historyTInterp_reg _ _ _ _).mp $$ HH with ⟨HI, HR⟩
  -- the check at `n`
  imod reg_check n h σ tp _ _ Ω₂ W₂ FW₂ $$ HR HI MI with ⟨HR, HI, MI, %l, #B⟩
  ihave HH := (historyTInterp_reg h n σ tp).mpr $$ [HI HR]
  · iframe HI HR
  imod run_step 0 hsch hcnt hδ hLb₂ hFLb₂ hh $$ [HH MI HT] with H
  · iframe HH MI HT
  imodintro
  iapply alc_wand $$ [] H
  iintro H
  unfold runStepPost
  imod H with ⟨%σ', %tp', %es', %Ψ', %g', %v', %Ω', %W', %FW', %⟨h₃, hF₃, h₄, -⟩, -, HH, MI, HT⟩
  icases (historyTInterp_reg _ _ _ _).mp $$ HH with ⟨HI, HR⟩
  imodintro
  have hf : schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
      OWitInvLb (fairMeasure (γ (n + 1))) Ω' W' ∧
      FairInvLb (fun f => δ f (n + 1)) FW' ∧ HistTrace (h ++ [(σ', tp', es')]) τf :=
    ⟨hsch, hcnt, hδ, h₃, hF₃, h₄⟩
  iapply record_elim G
    (Sys := sysLwp (Expr := Expr) (State := State) (Event := Event) (Val := Val) (GF := GF))
    $$ TF ST %hf B
  iframe HI MI
  unfold sysLwp
  iframe HR
  iexists Ψ'
  iexact HT

end Lwp

/-- The pieces of the initial threads in the premise of the adequacy theorems, when no initial
thread is crashed. -/
theorem init_threads_of_not_crashed {Expr State Event Val : Type} [Language Expr State Event Val]
    [Crash Expr State Event Val] {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] {σ : State}
    {tp : ThreadPool Expr} (h : ∀ j, ¬ Cfg.Crashed (tp, σ) j) :
    ([∗list] j ∈ List.range tp.length,
        (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) ⊢@{IProp GF}
      [∗list] j ∈ List.range tp.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅ :=
  BigSepL.bigSepL_mono fun {_ j} _ => by
    iintro ⟨H, Hc⟩
    iframe Hc
    iapply H $$ %(h j)

/-- **Theorem 1 (adequacy), with the state interpretation asked late.** If, for every allocation
of the temporal ghost state, the initial resources give a state interpretation and a resource `P`
that guarantees `G` and `lWP`s for the initial threads, then every behavior from the initial
configuration on which the threads are fairly scheduled and the declared fairness assumptions hold
(on its configurations) satisfies `G.external`, hence `R`. The initial resources are the ordinal
credits; each initial thread's empty bill, and its running handle and empty children if it is not
crashed; the counts of all assumptions at `0`. The state interpretation starts with no events. -/
theorem lwp_adequacy_temporal_si_late {Expr State Event Val Ectx : Type}
    [Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
    {GF : BundledGFunctors} {Idx : Type} [TemporalGpreS Idx Expr State Event GF]
    [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrSpec Expr State Event GF)
    (R : TrProp (EventCfg Expr State Event)) (hGR : G.external ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) :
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
    R τ := by
  intro hwp
  apply hGR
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
  have hFLb₀ : FairInvLb (fun f => δ f 0) ∅ := fairInvLb_empty _
  refine G.adeq iprop(emp) ⟨0, τf⟩ ?_
  refine SatFUpd.fupd (S := iPropSatLcAtFrame (GF := GF) iprop(emp)) (E₁ := ∅) (E₂ := ⊤) ?_
  refine sat_alc (S := iPropSatLcAtFrame (GF := GF) iprop(emp) ∅) (A := Ordinal.{1}) ?_
  refine SatFUpd.fupd (S := iPropSatLcAtFrame (GF := GF) iprop(emp)) (E₁ := ⊤) (E₂ := ∅) ?_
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
  icases H with ⟨Hs, Hwp⟩
  imod Hhist $$ %SI Hs with HH
  have hTI : regAuth (Expr := Expr) (State := State) (GF := GF) [] ⊢
      regState (Expr := Expr) (State := State) (GF := GF) :=
    regStateWith_init _
  ihave HTI := hTI $$ HR
  ihave HHT := (historyTInterp_reg [(σ, tp, (τf 0).events)] 0 σ tp).mpr $$ [HH HTI]
  · iframe HH HTI
  iapply lwp_adequacy_internal Ψ G hsch hγc hδ hLb₀ hFLb₀ hh₀
  iframe HHT HM Hwp

/-- **Theorem 1 (adequacy).** If, for every allocation of the temporal ghost state, the initial
resources give a resource `P` that guarantees `G` and `lWP`s for the initial threads, then every
behavior from the initial configuration on which the threads are fairly scheduled and the declared
fairness assumptions hold (on its configurations) satisfies `G.external`, hence `R`. The state
interpretation starts with no events; each initial thread gets its empty bill, and its running
handle and empty children if it is not crashed; the counts of all assumptions start at `0`. -/
theorem lwp_adequacy_temporal {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
    [EvContext Expr Ectx] [Crash Expr State Event Val] {GF : BundledGFunctors}
    {Idx : Type} [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    (σ : State) (tp : ThreadPool Expr) (G : TrSpec Expr State Event GF)
    (R : TrProp (EventCfg Expr State Event)) (hGR : G.external ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ))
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
    R τ := by
  refine lwp_adequacy_temporal_si_late (Ectx := Ectx) σ tp G R hGR τ hbeh hfair hhold hpos hinit
    fun {_ _} => ?_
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
