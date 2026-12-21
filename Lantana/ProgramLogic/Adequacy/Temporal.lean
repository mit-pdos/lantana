/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Adequacy.RunStep
public import Lantana.ProgramLogic.TemporalRun
public import Lantana.ProgramLogic.WeakestPre.Fits
public import NoStepIndex.Model.Inv.Soundness

/-! # Adequacy: temporal adequacy

`plwp_adequacy_temporal`: every fair run from `(tp, σ)` (`FairFrom`) satisfies `G`, when the
initial element of the cells of the model and of the trace layer, beside the user's resource,
gives, after a basic update that chooses a decoder that fits below `b` and postconditions that fit
at `b`, under the masked and the model update at `.rank b`, the state interpretation, a resource
`P` that guarantees `G` at some level, and the judgments of the threads. The soundness step is
the package's (`fupd_soundness_of_holds`).

The running system of the judgment (`sysLwp`) is the registry state, the whole base of the
registry and the running threads for some postconditions that fit. It fits under `.rank b`
(`fitsUnder_sysLwp`), so that the records range over it, and its physical step (`physStep_lwp`)
gives its one-step property at every level (`sysStep_lwp`). See `docs/adequacy.md`, §5.1.

## Main statements
`FairFrom`, `sysLwp`, `fitsUnder_sysLwp`, `physStep_lwp`, `sysStep_lwp`, `plwp_adequacy_from`,
`plwp_adequacy_temporal` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

/-! ## Fair runs from a configuration -/

section Run

variable {Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val]

/-- A fair run from the configuration `(tp, σ)`: a behavior, fairly scheduled, on which the
fairness assumptions that the language declares at `Idx` hold, and whose first position, the
current one, has the configuration `(tp, σ)`. -/
structure FairFrom (Idx : Type) [Fairness.Assumptions Idx Expr State] (σ : State)
    (tp : ThreadPool Expr) (τ : Trace (EventCfg Expr State Event)) : Prop where
  /-- Some thread takes a trace step at every position. -/
  behavior : isBehavior τ
  /-- The scheduling is fair. -/
  fair : fairScheduling τ
  /-- The declared fairness assumptions hold. -/
  hold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)
  /-- The current position is the first. -/
  pos : τ.pos = 0
  /-- The first configuration is `(tp, σ)`. -/
  init : (τ.seq 0).cfg = (tp, σ)

variable {Idx : Type} [Fairness.Assumptions Idx Expr State] {σ : State} {tp : ThreadPool Expr}
  {τf : Nat → EventCfg Expr State Event}

/-- A fair run from `(tp, σ)` is a fair run at its first position: with a fair schedule and its
counters, the counters of the declared assumptions, and the history of the first position, at
the model of no obligation. -/
theorem FairFrom.exists_fairRunAt (hτ : FairFrom Idx σ tp ⟨0, τf⟩) :
    ∃ (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat),
      FairRunAt τf sched γ δ [(σ, tp, (τf 0).events)] 0 ∅ ∅ ∅ := by
  obtain ⟨sched, γ, hsch, hγ⟩ := exists_fair_schedule_schedCounters hτ.behavior hτ.fair
  obtain ⟨δ, hδ⟩ := Fairness.Assumptions.exists_counters hτ.hold
  have hh₀ : HistTrace [(σ, tp, (τf 0).events)] τf := by
    intro n' σ' tp' es' hn'
    cases n' with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hn'
      obtain ⟨rfl, rfl, rfl⟩ := hn'
      exact Prod.ext hτ.init rfl
    | succ n' => simp at hn'
  exact ⟨sched, γ, δ, hsch, hγ, hδ, MapForall2.empty, fairInvLb_empty _, hh₀⟩

end Run

/-! ## The running system of the judgment -/

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [L : LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

/-- The running system of the judgment under the bound `β` at the decoder `d`: the registry
state, the whole of its base and the running threads of the pool, for some postconditions that
fit under `β`. -/
def sysLwp (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) :
    SysT B GF Expr State :=
  sysOf β d fun _ _ tp => iprop((∃ m, regBase 1 m) ∗
    ∃ Ψ : ThreadId → Val → iProp B GF, ⌜∀ j v, FitsUnder β (Ψ j v)⌝ ∗ threadsRun β d tp Ψ)

/-- The history and the temporal interpretation: the history, the registry state and the whole
base of the registry. -/
theorem historyTInterp_reg (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyTInterp β d h n σ tp ⊣⊢
      historyInterp h n σ tp ∗ regState β d ∗ ∃ m, regBase 1 m :=
  .rfl

section Fits

variable {b : Ordinal.{2}} [DecBelow d b] {Ψ : ThreadId → Val → iProp B GF}

/-- Under `.rank b`, a running thread whose postcondition fits at `b` fits at `b`. -/
theorem fits_threadRun (hb : Rank.zero < b) (hP : LProgramRank B GF Expr State Event Val b)
    (hΨ : ∀ j v, Fits b (Ψ j v)) (j : ThreadId) (e : Expr) :
    Fits b (threadRun (.rank b) d j e Ψ) := by
  unfold threadRun
  split
  · exact lwp.fits_liftTerm hΨ j _
  · exact fits_plwp hb hP (LCallSpec.PreservesFits.empty b) (lwp.fits_liftTerm hΨ j)

/-- Under `.rank b`, the running threads with postconditions that fit at `b` fit at `b`. -/
theorem fits_threadsRun (hb : Rank.zero < b) (hP : LProgramRank B GF Expr State Event Val b)
    (hΨ : ∀ j v, Fits b (Ψ j v)) (tp : ThreadPool Expr) :
    Fits b (threadsRun (.rank b) d tp Ψ) :=
  Fits.bigSepL fun j e => fits_threadRun hb hP hΨ j e

/-- **The running system fits under the bound** `.rank b`, at a decoder that fits below `b`,
where the program parameters fit at `b`. -/
theorem fitsUnder_sysLwp (hb : Rank.zero < b) (hP : LProgramRank B GF Expr State Event Val b)
    (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    FitsUnder (.rank b) (sysLwp (.rank b) d n σ tp) :=
  fitsUnder_sysOf hb hP (fun _ _ tp =>
    (Fits.exists fun _ => HasRank.fits_of_le (Rank.zero_le b)).sep <|
      Fits.exists fun _ => fits_pure_sep fun hΨ =>
        fits_threadsRun hb hP (fun j v => fitsUnder_rank_iff.1 (hΨ j v)) tp) n σ tp

end Fits

/-- **The physical step of the judgment**: one step of the run, with the registry carried in the
history and the temporal interpretation; the forked threads get `forkPost`, which fits. -/
theorem physStep_lwp (hfork : ∀ j v, FitsUnder β (L.forkPost j v)) :
    ⊢ physStep β d (sysLwp β d) := by
  unfold physStep
  iintro !> %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %hr ⟨HI, MI, HS⟩
  unfold sysLwp sysOf
  icases HS with ⟨HR, HB, %Ψ, %hΨ, HT⟩
  ihave HH := (historyTInterp_reg (β := β) (d := d) h n σ tp).mpr $$ [HI HR HB]
  · iframe HI HR HB
  imod run_step (Ψ := Ψ) hr $$ [HH MI HT] with H
  · iframe HH MI HT
  unfold runStepPost
  icases H with ⟨%σ', %tp', %es', %g', %v', %Ω', %W', %FW', %⟨hs, hr', -⟩, HH, MI, HT⟩
  icases (historyTInterp_reg (β := β) (d := d) (h ++ [(σ', tp', es')]) (n + 1) σ' tp').mp
    $$ HH with ⟨HI, HR, HB⟩
  imodintro
  iexists σ', tp', es', g', v', Ω', W', FW'
  isplitr
  · ipureintro
    exact ⟨hs, hr'⟩
  dsimp only
  iframe HI MI HR HB
  iexists postFork Ψ L.forkPost tp.length
  iframe HT
  ipureintro
  intro j w
  by_cases hj : j < tp.length
  · rw [postFork_lt hj]
    exact hΨ j w
  · rw [postFork_ge (Nat.not_lt.mp hj)]
    exact hfork j w

section Rank

variable {b : Ordinal.{2}} [DecBelow d b]

/-- **The one-step property of the judgment** under `.rank b` at every level, from its physical
step, as the running system fits under the bound. -/
theorem sysStep_lwp (hb : Rank.zero < b) (hP : LProgramRank B GF Expr State Event Val b)
    (s : Ordinal.{0}) : ⊢ sysStep (.rank b) d s (sysLwp (.rank b) d) :=
  sysStep_sysOf (fitsUnder_sysLwp hb hP)
    (physStep_lwp fun j v => fitsUnder_rank_iff.2 (hP.fits_forkPost j v)) s

/-- **The program logic from the position `n` of a fair run**: a model update to a resource `P`
that guarantees `G` at some level and to the judgments of the threads, whose postconditions fit,
gives `G` at `n`. -/
theorem plwp_adequacy_from (hb : Rank.zero < b) (hP : LProgramRank B GF Expr State Event Val b)
    {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State} {tp : ThreadPool Expr}
    (Ψ : ThreadId → Val → iProp B GF) (hΨ : ∀ j v, Fits b (Ψ j v)) {g : List MEvent} {v : Nat}
    {Ω : Obligations} {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)}
    {τf : Nat → EventCfg Expr State Event} {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat}
    {δ : Idx → Nat → Nat} (G : TrProp (EventCfg Expr State Event))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    historyTInterp (.rank b) d h n σ tp ∗
        modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
        mupd (.rank b) d ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : iProp B GF),
          guarAt (.rank b) d s P G ∗ P ∗
          (P -∗ mupd (.rank b) d ⊤ ⊤
            iprop([∗list] j ↦ e ∈ tp, plwp (.rank b) d ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ)))) ⊢
      fupd (.rank b) d ⊤ ⊤ iprop(⌜G ⟨n, τf⟩⌝) := by
  have hγ := owitInvLbMonoFair_fairMeasure (γ n)
  have hrun : mupd (.rank b) d ⊤ ⊤
        iprop([∗list] j ↦ e ∈ tp, plwp (.rank b) d ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ)) ⊢
      mupd (.rank b) d ⊤ ⊤ (threadsRun (.rank b) d tp Ψ) :=
    (mupd_mono (plwps_threadsRun tp)).trans mupd_trans
  iintro ⟨HH, MI, HW⟩
  imod mupd_modelInterp_run (fairMeasure (γ n)) hγ (fun f => δ f n) ⊤ ⊤ h n σ tp g v Ω W FW
    tp.length _ _ hr.owit hr.fair $$ HW HH MI
    with ⟨⟨%s, %P, #HG, HP, HW⟩, HH, %g₁, %v₁, %Ω₁, %W₁, %FW₁, %⟨-, hLb₁, hFLb₁⟩, MI⟩
  icases (historyTInterp_reg (β := .rank b) (d := d) h n σ tp).mp $$ HH with ⟨HI, HR⟩
  ihave ⟨#TF, HI, MI, HP⟩ := guarAt_elim_keep s P G h n σ tp _ _ Ω₁ W₁ FW₁ tp.length
    (Cfg.Crashed (tp, σ)) $$ HG [HI MI HP]
  · iframe HI MI HP
  ispecialize HW $$ HP
  ihave HW := hrun $$ HW
  ihave HH := (historyTInterp_reg (β := .rank b) (d := d) h n σ tp).mpr $$ [HI HR]
  · iframe HI HR
  imod mupd_modelInterp_run (fairMeasure (γ n)) hγ (fun f => δ f n) ⊤ ⊤ h n σ tp _ _ Ω₁ W₁ FW₁
    tp.length _ _ hLb₁ hFLb₁ $$ HW HH MI
    with ⟨HT, HH, %g₂, %v₂, %Ω₂, %W₂, %FW₂, %⟨-, hLb₂, hFLb₂⟩, MI⟩
  icases (historyTInterp_reg (β := .rank b) (d := d) h n σ tp).mp $$ HH with ⟨HI, HR, HB⟩
  ihave #ST := sysStep_lwp (d := d) hb hP s
  ihave #RD := (reads_sysOf s : ⊢ reads (.rank b) d s (sysLwp (.rank b) d))
  have hr₂ : FairRunAt τf sched γ δ h n Ω₂ W₂ FW₂ :=
    ⟨hr.schedule, hr.counters, hr.assumptions, hLb₂, hFLb₂, hr.hist⟩
  iapply record_elim_step (Sys := ⟨sysLwp (.rank b) d, fitsUnder_sysLwp hb hP⟩)
    (Std.le_refl _) hr₂ $$ [TF ST RD HI MI HR HB HT]
  unfold sysLwp sysOf
  dsimp only
  iframe TF ST RD HI MI HR HB
  iexists Ψ
  iframe HT
  ipureintro
  exact fun j v => fitsUnder_rank_iff.2 (hΨ j v)

end Rank

/-! ## The start of a run -/

section Init

omit [InvIn GF U] [EvContext Expr Ectx] [TraceIn Expr State Event B] L
  [Fairness.Assumptions Idx Expr State] in
/-- The pieces of the threads of the pool `tp` at the state `σ`, which adequacy hands to its
premise: the empty bill of every thread and, unless it is crashed, its running handle and its
empty children. Reducible, so that the proof mode sees the list through it. -/
abbrev initPieces (σ : State) (tp : ThreadPool Expr) : iProp B GF :=
  iprop([∗list] j ∈ List.range tp.length,
    (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅)

omit [InvIn GF U] [EvContext Expr Ectx] [TraceIn Expr State Event B] L
  [Fairness.Assumptions Idx Expr State] in
/-- The pieces of the threads when no thread of the pool is crashed. -/
theorem initPieces_of_not_crashed {σ : State} {tp : ThreadPool Expr}
    (h : ∀ j, ¬ Cfg.Crashed (tp, σ) j) :
    initPieces σ tp ⊢@{iProp B GF}
      [∗list] j ∈ List.range tp.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅ :=
  BigSepL.bigSepL_mono fun {_ j} _ => by
    iintro ⟨H, Hc⟩
    iframe Hc
    iapply H $$ %(h j)

omit [InvIn GF U] [EvContext Expr Ectx] L [Fairness.Assumptions Idx Expr State] in
/-- **The initial element of the cells of the model and of the trace layer** gives the model of
no obligation at the pool `tp`, the pieces of its threads, the user's half of the counts at zero,
the history of the one entry `(σ, tp, es)`, the empty registry and the whole base of the
registry. -/
theorem ownBaseIn_init (σ : State) (tp : ThreadPool Expr) (es : List Event) :
    ownBaseIn (modelInit Idx 0) ∗ ownBaseIn (traceInit (σ, tp, es)) ⊢@{iProp B GF}
      |==> (modelInterp [(0, ∅)] 0 ∅ ∅ ∅ 0 tp.length (Cfg.Crashed (tp, σ)) ∗ initPieces σ tp ∗
        Fair.counts (fun _ : Idx => some 0) ∗ histAuth [(σ, tp, es)] ∗
        regAuth ([] : List (Nat × RegEntry (EventCfg Expr State Event))) ∗ regBase 1 0) := by
  iintro ⟨HM, HT⟩
  icases modelInterp_init 0 (Cfg.Crashed (tp, σ)) $$ HM with ⟨HM, Hc⟩
  icases ownBaseIn_traceInit (σ, tp, es) $$ HT with ⟨Hh, Hr, Hb⟩
  unfold modelInterp
  icases HM with ⟨HH, Hs, Hf, Hw, HFW, %hI⟩
  imod Th.alloc_threads (B := B) (GF := GF) ∅ 0 tp.length (Cfg.Crashed (tp, σ)) $$ Hf
    with ⟨Hf, Hk⟩
  rw [Nat.zero_add, ← List.range_eq_range']
  imodintro
  iframe HH Hs Hf Hw HFW Hk
  isplitr
  · ipureintro
    exact hI
  isplitl [Hc]
  · iapply Fair.counts_of_ofair $$ Hc
  isplitl [Hh]
  · unfold histAuth
    iexact Hh
  isplitl [Hr]
  · iapply regAuth_init $$ Hr
  · iapply regBase_init $$ Hb

/-- The history and the temporal interpretation at the start of a run: the history of the one
entry, the empty registry, the whole base of the registry and the state interpretation. -/
theorem historyTInterp_init (σ : State) (tp : ThreadPool Expr) (es : List Event) :
    histAuth [(σ, tp, es)] ∗ regAuth ([] : List (Nat × RegEntry (EventCfg Expr State Event))) ∗
        regBase 1 0 ∗ stateInterp σ [] tp ⊢@{iProp B GF}
      historyTInterp β d [(σ, tp, es)] 0 σ tp := by
  iintro ⟨Hh, Hr, Hb, Hs⟩
  unfold historyTInterp regStateFull regState
  isplitl [Hh Hs]
  · iapply historyInterp_init $$ [$Hh $Hs]
  isplitl [Hr]
  · iapply regStateWith_init $$ Hr
  · iexists 0
    iexact Hb

end Init

/-! ## Temporal adequacy -/

/-- **Temporal adequacy.** Every fair run from `(tp, σ)` satisfies `G`, when, from the initial
element of the cells of the model and of the trace layer beside the user's resource `Q`, with the
pieces of the threads and the counts, a basic update chooses a decoder `d` that fits below `b`
and postconditions `Ψ` that fit at `b`, and then, under `.rank b` at `d`, a masked update gives the
state interpretation and a model update to a resource `P` that guarantees `G` at some level `s`,
and to the judgments of the threads. The program parameters fit at `b` (`hP`). -/
theorem plwp_adequacy_temporal {b : Ordinal.{2}} (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) {Q : iProp B GF} {σ : State}
    {tp : ThreadPool Expr} {G : TrProp (EventCfg Expr State Event)}
    (hQ : ∀ es : List Event, Initial (.rank b)
      iprop(ownBaseIn (modelInit Idx 0) ∗ ownBaseIn (traceInit (σ, tp, es)) ∗ Q))
    (h : Q ⊢ initPieces σ tp -∗ Fair.counts (fun _ : Idx => some 0) -∗
      |==> ∃ (d : Label Ordinal.{2} B GF U → iProp B GF) (Ψ : ThreadId → Val → iProp B GF),
        ⌜DecBelow d b ∧ ∀ j v, Fits b (Ψ j v)⌝ ∗
        fupd (.rank b) d ⊤ ⊤ iprop(stateInterp σ [] tp ∗
          mupd (.rank b) d ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : iProp B GF),
            guarAt (.rank b) d s P G ∗ P ∗
            (P -∗ mupd (.rank b) d ⊤ ⊤
              iprop([∗list] j ↦ e ∈ tp, plwp (.rank b) d ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ))))))
    {τ : Trace (EventCfg Expr State Event)} (hτ : FairFrom Idx σ tp τ) : G τ := by
  obtain ⟨pos, τf⟩ := τ
  obtain rfl : pos = 0 := hτ.pos
  obtain ⟨sched, γ, δ, hr⟩ := hτ.exists_fairRunAt
  refine fupd_soundness_of_holds (E := ⊤) (hQ (τf 0).events) ?_
  iintro ⟨HM, HT, HQ⟩
  imod ownBaseIn_init σ tp (τf 0).events $$ [HM HT] with ⟨HM, Hk, Hcnt, Hh, Hr, Hb⟩
  · iframe HM HT
  imod h $$ HQ Hk Hcnt with ⟨%d, %Ψ, %⟨hd, hΨ⟩, H⟩
  have := hd
  imodintro
  iexists d
  imod H with ⟨Hs, Hwp⟩
  ihave HH := historyTInterp_init (β := .rank b) (d := d) σ tp (τf 0).events $$ [Hh Hr Hb Hs]
  · iframe Hh Hr Hb Hs
  iapply plwp_adequacy_from (d := d) hb hP Ψ hΨ G hr
  iframe HH HM Hwp

end Lantana
