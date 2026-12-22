/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Adequacy.Temporal

/-! # Adequacy: safety

`plwp_adequacy_safety`: on every fair run from `(tp, σ)`, no thread of the pool is ever stuck and
the thread `j` of the pool, once terminated, satisfies `Φ j` (`safetyIris`), when the initial
element of the cells of the model and of the trace layer, beside the user's resource, gives, after
a basic update that chooses a decoder, under the masked and the model update, the state
interpretation and the judgments of the threads with the pure postconditions `Φ`. Safety reads no
record: it holds under every bound, and nothing needs to fit. The running threads are safe at
every later position by an induction on the number of steps over `run_step`
(`threadsRun_safety`).

`plwp_adequacy_temporal_safety` gives a temporal property and safety on the same runs;
`plwp_adequacy_temporal_notStuck`, its corollary, gives that no thread is ever stuck from the
premise of temporal adequacy. See `docs/adequacy.md`, §5.5.

## Main statements
`safetyIris`, `threadsRun_safety`, `plwp_adequacy_safety`, `plwp_adequacy_temporal_safety`,
`plwp_adequacy_temporal_notStuck` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

/-! ## Safety at a position -/

section Defs

variable {Expr State Event Val : Type} [Language Expr State Event Val]

/-- If thread `j` has terminated with the value `v`, then `Φ j v`. -/
def Cfg.IfTermVal (j : ThreadId) (Φ : ThreadId → Val → Prop) (ρ : Cfg Expr State) : Prop :=
  ∀ e v, ρ.1[j]? = some e → toVal e = some v → Φ j v

/-- The safety facts at the current position: no thread of the pool is stuck and a terminated
thread `j` satisfies `Φ j`. -/
def safeNow (j : ThreadId) (Φ : ThreadId → Val → Prop) : TrProp (EventCfg Expr State Event) :=
  TrProp.atomic (fun c => c.cfg.NotStuck) ∧ₜ
    TrProp.atomic (fun c => Cfg.IfTermVal j Φ c.cfg)

/-- Safety along a run: always, no thread of the pool is stuck and a terminated thread `j`
satisfies `Φ j`. -/
def safetyIris (j : ThreadId) (Φ : ThreadId → Val → Prop) : TrProp (EventCfg Expr State Event) :=
  □ₜ safeNow j Φ

/-- Safety of the thread `j` is monotone in the property of its value at `j`. -/
theorem safetyIris_mono {j : ThreadId} {Φ Ψ : ThreadId → Val → Prop} (h : ∀ v, Φ j v → Ψ j v) :
    (safetyIris j Φ : TrProp (EventCfg Expr State Event)) ⊆ safetyIris j Ψ :=
  TrProp.always_mono fun _ hs => ⟨hs.1, fun e v he hv => h v (hs.2 e v he hv)⟩

end Defs

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [L : LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

/-! ## The running threads are safe -/

/-- The running threads are safe at the position `n + k`, for a thread `j` of the pool whose
postcondition implies `Φ j`. -/
theorem threadsRun_safety (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId)
    (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (k : Nat) :
    ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (Ψ : ThreadId → Val → iProp B GF) (g : List MEvent) (v : Nat) (Ω : Obligations)
      (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)),
      FairRunAt τf sched γ δ h n Ω W FW → j < tp.length → (∀ v, Ψ j v ⊢ ⌜Φ j v⌝) →
      historyTInterp β d h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
        threadsRun β d tp Ψ ⊢ fupd β d ⊤ ⊤ iprop(⌜safeNow j Φ ⟨n + k, τf⟩⌝) := by
  induction k with
  | zero =>
    intro h n σ tp Ψ g v Ω W FW hr _ hΨ
    iintro ⟨HH, HM, HT⟩
    icases persistent_entails_left (threadsRun_ifTermVal (β := β) (d := d) (tp := tp) hΨ) $$ HT
      with ⟨HT, %hval⟩
    icases persistent_entails_left (historyTInterp_wf (β := β) (d := d) h n σ tp) $$ HH with
      ⟨HH, %⟨-, es, hlast⟩⟩
    have hnow := hr.hist n σ tp es hlast
    imod run_step (Ψ := Ψ) hr $$ [HH HM HT] with H
    · iframe HH HM HT
    unfold runStepPost
    icases H with ⟨%σ', %tp', %es', %g', %v', %Ω', %W', %FW', %⟨-, -, hns, -⟩, -⟩
    imodintro
    ipureintro
    unfold safeNow TrProp.and TrProp.atomic
    refine ⟨hns, ?_⟩
    simp only [Trace.now, Nat.add_zero, hnow]
    exact hval
  | succ k ih =>
    intro h n σ tp Ψ g v Ω W FW hr hj hΨ
    iintro ⟨HH, HM, HT⟩
    imod run_step (Ψ := Ψ) hr $$ [HH HM HT] with H
    · iframe HH HM HT
    unfold runStepPost
    icases H with ⟨%σ', %tp', %es', %g', %v', %Ω', %W', %FW', %⟨-, hr', -, hle⟩, HH, HM, HT⟩
    have hΨ' : ∀ v, postFork Ψ L.forkPost tp.length j v ⊢ ⌜Φ j v⌝ := by
      rw [postFork_lt hj]
      exact hΨ
    rw [show n + (k + 1) = n + 1 + k by omega]
    iapply ih (h ++ [(σ', tp', es')]) (n + 1) σ' tp' _ g' v' Ω' W' FW' hr'
      (Nat.lt_of_lt_of_le hj hle) hΨ'
    iframe HH HM HT

/-! ## Safety adequacy -/

/-- **Safety adequacy.** On every fair run from `(tp, σ)`, no thread of the pool is ever stuck,
and the thread `j` of the pool, once terminated, satisfies `Φ j`, when, from the initial element of
the cells of the model and of the trace layer beside the user's resource `Q`, with the pieces of
the threads and the counts, a basic update chooses a decoder `d`, and then, under `β` at `d`, a
masked update gives the state interpretation and a model update the judgments of the threads with
the postconditions `Φ`. The runs are the fair ones: nothing is stated of a configuration that no
fair run reaches. -/
theorem plwp_adequacy_safety {Q : iProp B GF} {σ : State} {tp : ThreadPool Expr} (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
    (hQ : ∀ es : List Event, Initial β
      iprop(ownBaseIn (modelInit Idx 0) ∗ ownBaseIn (traceInit (σ, tp, es)) ∗ Q))
    (h : Q ⊢ initPieces σ tp -∗ Fair.counts (fun _ : Idx => some 0) -∗
      |==> ∃ d : Label Ordinal.{2} B GF U → iProp B GF,
        fupd β d ⊤ ⊤ iprop(stateInterp σ [] tp ∗
          mupd β d ⊤ ⊤ iprop([∗list] i ↦ e ∈ tp,
            plwp β d ∅ ⊥ i ⊤ e (lwp.liftTerm i fun i v => iprop(⌜Φ i v⌝)))))
    (hj : j < tp.length) {τ : Trace (EventCfg Expr State Event)} (hτ : FairFrom Idx σ tp τ) :
    safetyIris j Φ τ := by
  obtain ⟨pos, τf⟩ := τ
  obtain rfl : pos = 0 := hτ.pos
  obtain ⟨sched, γ, δ, hr⟩ := hτ.exists_fairRunAt
  refine TrProp.always_iff.mpr (fupd_soundness_of_holds (E := ⊤) (hQ (τf 0).events) ?_)
  iintro ⟨HM, HT, HQ⟩
  imod ownBaseIn_init σ tp (τf 0).events $$ [HM HT] with ⟨HM, Hk, Hcnt, Hh, Hr, Hb⟩
  · iframe HM HT
  imod h $$ HQ Hk Hcnt with ⟨%d, H⟩
  imodintro
  iexists d
  imod H with ⟨Hs, Hwp⟩
  ihave HH := historyTInterp_init (β := β) (d := d) σ tp (τf 0).events $$ [Hh Hr Hb Hs]
  · iframe Hh Hr Hb Hs
  ihave Hwp := (mupd_mono (plwps_threadsRun tp)).trans mupd_trans $$ Hwp
  imod mupd_modelInterp_run (fairMeasure (γ 0)) (owitInvLbMonoFair_fairMeasure _)
    (fun f => δ f 0) ⊤ ⊤ [(σ, tp, (τf 0).events)] 0 σ tp [(0, ∅)] 0 ∅ ∅ ∅ tp.length _ _ hr.owit
    hr.fair $$ Hwp HH HM with ⟨HT, HH, %g', %v', %Ω', %W', %FW', %⟨-, hLb', hFLb'⟩, HM⟩
  iapply fupd_pure_forall
  iintro %k
  iapply threadsRun_safety τf sched γ δ j Φ k _ 0 σ tp (fun i v => iprop(⌜Φ i v⌝)) _ _ Ω' W' FW'
    ⟨hr.schedule, hr.counters, hr.assumptions, hLb', hFLb', hr.hist⟩ hj (fun _ => .rfl)
  iframe HH HM HT

/-- **Temporal adequacy and safety on the same runs**, from the premise of temporal adequacy
with the pure postconditions `Φ`, which fit. -/
theorem plwp_adequacy_temporal_safety {b : Ordinal.{2}} (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) {Q : iProp B GF} {σ : State}
    {tp : ThreadPool Expr} {G : TrProp (EventCfg Expr State Event)} (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
    (hQ : ∀ es : List Event, Initial (.rank b)
      iprop(ownBaseIn (modelInit Idx 0) ∗ ownBaseIn (traceInit (σ, tp, es)) ∗ Q))
    (h : Q ⊢ initPieces σ tp -∗ Fair.counts (fun _ : Idx => some 0) -∗
      |==> ∃ d : Label Ordinal.{2} B GF U → iProp B GF, ⌜DecBelow d b⌝ ∗
        fupd (.rank b) d ⊤ ⊤ iprop(stateInterp σ [] tp ∗
          mupd (.rank b) d ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : iProp B GF),
            guarAt (.rank b) d s P G ∗ P ∗
            (P -∗ mupd (.rank b) d ⊤ ⊤ iprop([∗list] i ↦ e ∈ tp,
              plwp (.rank b) d ∅ ⊥ i ⊤ e (lwp.liftTerm i fun i v => iprop(⌜Φ i v⌝)))))))
    (hj : j < tp.length) {τ : Trace (EventCfg Expr State Event)} (hτ : FairFrom Idx σ tp τ) :
    G τ ∧ safetyIris j Φ τ := by
  refine ⟨plwp_adequacy_temporal hb hP hQ ?_ hτ, plwp_adequacy_safety j Φ hQ ?_ hj hτ⟩
  · iintro HQ Hk Hcnt
    imod h $$ HQ Hk Hcnt with ⟨%d, %hd, H⟩
    imodintro
    iexists d, fun i v => iprop(⌜Φ i v⌝)
    iframe H
    ipureintro
    exact ⟨hd, fun _ _ => fits_pure _ _⟩
  · iintro HQ Hk Hcnt
    imod h $$ HQ Hk Hcnt with ⟨%d, -, H⟩
    imodintro
    iexists d
    imod H with ⟨Hs, H⟩
    imodintro
    iframe Hs
    imod H with ⟨%s, %P, -, HP, Hwp⟩
    iapply Hwp $$ HP

/-- **No thread is ever stuck**, beside the temporal property, from the premise of temporal
adequacy, for a pool with a thread. -/
theorem plwp_adequacy_temporal_notStuck {b : Ordinal.{2}} (hb : Rank.zero < b)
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
    (htp : tp ≠ []) {τ : Trace (EventCfg Expr State Event)} (hτ : FairFrom Idx σ tp τ) :
    G τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ := by
  refine ⟨plwp_adequacy_temporal hb hP hQ h hτ, TrProp.always_mono (fun _ h => h.1) τ
    (plwp_adequacy_safety 0 (fun _ _ => True) hQ ?_ (List.length_pos_iff.mpr htp) hτ)⟩
  iintro HQ Hk Hcnt
  imod h $$ HQ Hk Hcnt with ⟨%d, %Ψ, -, H⟩
  imodintro
  iexists d
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  imod H with ⟨%s, %P, -, HP, Hwp⟩
  ispecialize Hwp $$ HP
  have hmono : ([∗list] j ↦ e ∈ tp, plwp (.rank b) d ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ)) ⊢
      [∗list] i ↦ e ∈ tp,
        plwp (.rank b) d ∅ ⊥ i ⊤ e (lwp.liftTerm i fun _ _ => iprop(⌜True⌝)) :=
    BigSepL.bigSepL_mono fun _ => plwp_mono fun _ => sep_mono_right (pure_intro trivial)
  iapply mupd_mono hmono $$ Hwp

end Lantana
