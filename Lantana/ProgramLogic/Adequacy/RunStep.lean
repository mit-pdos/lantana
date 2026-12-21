/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Adequacy.Step
public import Lantana.ProgramLogic.Obligations.Forest
public import Lantana.ProgramLogic.Record
public import Lantana.ProgramLogic.WeakestPre.WeakestPre

/-! # Adequacy: one step of the run

`run_step`: one step of a fair run, simulated by the judgments of the threads of the pool, which
threads the history and the temporal interpretation and the model, with the fairness witnesses
above the counters of the declared assumptions, under one masked update `fupd β d ⊤ ⊤`. A thread
runs against the empty call specification, whose judgment is a fixed point of the step functional
(`plwp_empty_fp`). After the step the threads of the pool keep their postconditions and the forked
threads get `forkPost` (`postFork`), so that postconditions that fit keep fitting. The owners of
the obligations are active at every position (`modelInterp_obligationsThreadActive`): a finished
thread holds its `Th.done` token. See `docs/adequacy.md`, §5.3.

## Main statements
`modelInterp_obligationsThreadActive`, `threadRun`, `threadsRun`, `postFork`, `plwps_threadsRun`,
`runStepPost`, `run_step` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)
open Iris.ProgramLogic.PrimStep (primStep Reducible)
open Lantana.Model
open Ordinals (Ordinal)

/-! ## Pure facts about the run -/

section Pure

variable {Expr State Event Val : Type} [Language Expr State Event Val]

theorem ThreadStep.inv {i : ThreadId} {ρ₁ ρ₂ : Cfg Expr State} {es : List Event}
    (h : ThreadStep i ρ₁ es ρ₂) :
    ∃ e₁ e₂ σ₂ efs, ρ₁.1[i]? = some e₁ ∧ primStep (e₁, ρ₁.2) es (e₂, σ₂, efs) ∧
      ρ₂ = (ρ₁.1.set i e₂ ++ efs, σ₂) := by
  cases h with
  | step he hs => exact ⟨_, _, _, _, he, hs, rfl⟩

/-- The history extended by the configuration and the events of the next position is a prefix of
the run. -/
theorem histTrace_snoc {h : List (HistEntry Expr State Event)}
    {τf : Nat → EventCfg Expr State Event} {n : Nat} {σ' : State} {tp' : ThreadPool Expr}
    {es' : List Event} (hh : HistTrace h τf) (hlen : h.length = n + 1)
    (hcfg : τf (n + 1) = ((tp', σ'), es')) : HistTrace (h ++ [(σ', tp', es')]) τf := by
  intro n' σ'' tp'' es'' hn'
  rcases Nat.lt_or_ge n' h.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hn'
    exact hh n' σ'' tp'' es'' hn'
  · rw [List.getElem?_append_right hge] at hn'
    rcases Nat.lt_or_ge (n' - h.length) 1 with h1 | h1
    · have hn'' : n' = n + 1 := by omega
      rw [show n' - h.length = 0 by omega] at hn'
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hn'
      obtain ⟨rfl, rfl, rfl⟩ := hn'
      subst hn''
      exact hcfg
    · rw [List.getElem?_eq_none (by simp; omega)] at hn'
      cases hn'

/-- The fair-scheduler measures of a counter satisfy the requirements of the model's witness
lower bounds. -/
theorem owitInvLbMonoFair_fairMeasure (c : Nat → Nat) : OWitInvLbMonoFair (fairMeasure c) :=
  ⟨fun _ _ _ _ h => fairMeasure_lt_mono h, fairMeasure_le_ub c⟩

end Pure

/-! ## The owners of the obligations are active -/

section Owners

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B] {Expr State Event Val : Type} [Language Expr State Event Val]

/-- The `Th.done` token of a finished thread `j` running `e` (`True` for a running one). -/
def doneToken (j : ThreadId) (e : Expr) : iProp B GF :=
  match toVal e with
  | some _ => Th.done j
  | none => iprop(True)

instance doneToken_persistent (j : ThreadId) (e : Expr) :
    Persistent (doneToken (B := B) (GF := GF) j e) := by
  unfold doneToken
  split <;> infer_instance

/-- The `Th.done` tokens of the finished threads of the pool `tp`. -/
def doneTokens (tp : ThreadPool Expr) : iProp B GF :=
  iprop([∗list] j ↦ e ∈ tp, doneToken j e)

instance doneTokens_persistent (tp : ThreadPool Expr) :
    Persistent (doneTokens (B := B) (GF := GF) tp) := by
  unfold doneTokens
  infer_instance

omit [Language Expr State Event Val] in
theorem modelInterp_owner_lt (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp g v Ω W FW n tc crashed ⊢@{iProp B GF}
      ⌜∀ k fu o, get? Ω k = some (.assigned fu o) → o < tc⌝ := by
  iintro HM
  icases (modelInterp_unfold ..).mp $$ HM with ⟨-, -, Hf, -, -⟩
  icases oforest_owner_lt Ω tc $$ Hf with %h
  ipureintro
  intro k fu o hk
  exact h k o (Obligations.ownerOf_eq hk)

/-- Every owner of an obligation is active at `ρ`, given the `Th.done` tokens of the finished
threads and the model at the crashed threads of `ρ`. -/
theorem modelInterp_obligationsThreadActive [Crash Expr State Event Val] {tp : ThreadPool Expr}
    {ρ : Cfg Expr State} (hτ : ρ.1 = tp) (g : List MEvent) (v : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (n : Nat) :
    doneTokens tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed ρ) ⊢@{iProp B GF}
      ⌜ObligationsThreadActive Ω ρ⌝ := by
  classical
  by_cases hact : ObligationsThreadActive Ω ρ
  · exact pure_intro hact
  simp only [ObligationsThreadActive, Classical.not_forall] at hact
  obtain ⟨k, fu, o, hk, hna⟩ := hact
  unfold doneTokens
  iintro ⟨#HD, HM⟩
  icases persistent_entails_left (modelInterp_owner_lt g v Ω W FW n tp.length _) $$ HM
    with ⟨HM, %hlt⟩
  obtain ⟨e, he⟩ : ∃ e, tp[o]? = some e :=
    Option.isSome_iff_exists.mp (by simpa using hlt k fu o hk)
  have heρ : ρ.1[o]? = some e := by rw [hτ]; exact he
  rcases hv : toVal e with _ | w
  · have hc : ρ.Crashed o := ⟨e, heρ, Classical.byContradiction fun hc => hna ⟨e, heρ, hv, hc⟩⟩
    icases modelInterp_not_owner_of_crashed hc (hlt k fu o hk) g v Ω W FW n $$ HM with %hno
    exact (hno k fu hk).elim
  ihave Hd := BigSepL.bigSepL_lookup he $$ HD
  have hd : doneToken (B := B) (GF := GF) o e = Th.done o := by simp [doneToken, hv]
  rw [hd]
  icases Th.done_modelInterp_not_owner o g v Ω W FW n tp.length _ $$ [$Hd $HM] with %hno
  exact (hno k fu hk).elim

omit [Language Expr State Event Val] in
/-- A stutter moves the model to the next position. -/
theorem modelInterp_step_pos (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp g v Ω W FW n tc crashed ⊢@{iProp B GF}
      |==> modelInterp (g ++ [(n + 1, Ω)]) (v + 1) Ω W FW (n + 1) tc crashed := by
  unfold modelInterp
  iintro ⟨HH, Hs, Hf, Hw, HFW, %hI⟩
  imod modelHistoryInterp_step g v (Nat.le_succ n) (Obligations.le_refl Ω) $$ HH with HH
  imodintro
  iframe HH Hs Hf Hw HFW
  ipureintro
  exact hI

end Owners

/-! ## The running threads -/

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [L : LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

/-- Thread `j` running `e` with the postcondition `lwp.liftTerm j Ψ` under the bound `β` at the
decoder `d`: a value has its postcondition, a running thread its judgment against the empty call
specification at the mask `⊤`. -/
def threadRun (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) (j : ThreadId)
    (e : Expr) (Ψ : ThreadId → Val → iProp B GF) : iProp B GF :=
  match toVal e with
  | some v => lwp.liftTerm j Ψ v
  | none => plwp β d ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ)

/-- The running threads of the pool `tp` with the postconditions `Ψ`. -/
def threadsRun (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (tp : ThreadPool Expr) (Ψ : ThreadId → Val → iProp B GF) : iProp B GF :=
  iprop([∗list] j ↦ e ∈ tp, threadRun β d j e Ψ)

/-- The postconditions after a step from a pool of length `len`: the threads of the pool keep
theirs, the forked threads get `fp`. -/
def postFork {X : Type _} (Ψ fp : ThreadId → X) (len : Nat) : ThreadId → X :=
  fun j => if j < len then Ψ j else fp j

section Threads

variable {Ψ : ThreadId → Val → iProp B GF} {j : ThreadId} {e : Expr}

omit [UCMRA B] [∀ X, UCMRA (GF X)] [InvIn GF U] [ModelIn Idx B] [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] L [Crash Expr State Event Val]
  [Fairness.Assumptions Idx Expr State] in
theorem postFork_lt {X : Type _} {Ψ fp : ThreadId → X} {len : Nat} (h : j < len) :
    postFork Ψ fp len j = Ψ j := by
  simp [postFork, h]

omit [UCMRA B] [∀ X, UCMRA (GF X)] [InvIn GF U] [ModelIn Idx B] [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] L [Crash Expr State Event Val]
  [Fairness.Assumptions Idx Expr State] in
theorem postFork_ge {X : Type _} {Ψ fp : ThreadId → X} {len : Nat} (h : len ≤ j) :
    postFork Ψ fp len j = fp j := by
  simp [postFork, Nat.not_lt.mpr h]

theorem threadRun_of_toVal {v : Val} (he : toVal e = some v) :
    threadRun β d j e Ψ = lwp.liftTerm j Ψ v := by
  simp [threadRun, he]

theorem threadRun_of_toVal_none (he : toVal e = none) :
    threadRun β d j e Ψ = plwp β d ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ) := by
  simp [threadRun, he]

/-- `threadRun j` reads the postcondition of `j` only. -/
theorem threadRun_congr {Ψ' : ThreadId → Val → iProp B GF} (h : Ψ' j = Ψ j) :
    threadRun β d j e Ψ' = threadRun β d j e Ψ := by
  have hl : lwp.liftTerm j Ψ' = lwp.liftTerm j Ψ := by
    funext v
    simp only [lwp.liftTerm, h]
  simp only [threadRun, hl]

theorem threadsRun_congr {tp : ThreadPool Expr} {Ψ' : ThreadId → Val → iProp B GF}
    (h : ∀ j, j < tp.length → Ψ' j = Ψ j) : threadsRun β d tp Ψ' = threadsRun β d tp Ψ := by
  unfold threadsRun
  exact BigSepL.bigSepL_eq fun hk => threadRun_congr (h _ (List.getElem?_eq_some_iff.mp hk).1)

theorem threadRun_doneToken : threadRun β d j e Ψ ⊢ doneToken j e := by
  rcases he : toVal e with _ | v
  · simp only [doneToken, he]
    exact true_intro
  · simp only [threadRun, doneToken, he, lwp.liftTerm]
    exact sep_elim_left

theorem threadsRun_doneTokens (tp : ThreadPool Expr) : threadsRun β d tp Ψ ⊢ doneTokens tp := by
  unfold threadsRun doneTokens
  exact BigSepL.bigSepL_mono fun _ => threadRun_doneToken

/-- The pure content of the postcondition of a finished thread `j`. -/
theorem threadsRun_ifTermVal {tp : ThreadPool Expr} {Φ : ThreadId → Val → Prop}
    (hΨ : ∀ v, Ψ j v ⊢ ⌜Φ j v⌝) :
    threadsRun β d tp Ψ ⊢ ⌜∀ e v, tp[j]? = some e → toVal e = some v → Φ j v⌝ := by
  rcases hj : tp[j]? with _ | e
  · exact pure_intro fun _ _ h => by cases h
  rcases he : toVal e with _ | v
  · exact pure_intro fun _ _ h h' => by cases h; rw [he] at h'; cases h'
  unfold threadsRun
  refine (BigSepL.bigSepL_lookup hj).trans ?_
  rw [threadRun_of_toVal he]
  refine sep_elim_right.trans ((hΨ v).trans (pure_mono fun hv e' v' h h' => ?_))
  cases h
  rw [he] at h'
  cases h'
  exact hv

/-- A judgment with the postcondition `lwp.liftTerm j Ψ` runs as thread `j`, after the model update
of its postcondition if it is a value. -/
theorem plwp_threadRun :
    plwp β d ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ) ⊢ mupd β d ⊤ ⊤ (threadRun β d j e Ψ) := by
  rcases he : toVal e with _ | v
  · rw [threadRun_of_toVal_none he]
    exact mupd_intro
  · rw [threadRun_of_toVal he]
    exact (lwpPre_fp_of_toVal_some plwp_empty_fp he).1

/-- The judgments of the threads of the pool run as the pool. -/
theorem plwps_threadsRun (tp : ThreadPool Expr) :
    ([∗list] j ↦ e ∈ tp, plwp β d ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ)) ⊢
      mupd β d ⊤ ⊤ (threadsRun β d tp Ψ) := by
  unfold threadsRun
  exact (BigSepL.bigSepL_mono fun _ => plwp_threadRun).trans (bigSepL_mupd _ ⊤ _)

/-- The forked threads `len + k` run with the postconditions `postFork Ψ L.forkPost len`. -/
theorem forks_threadsRun (len : Nat) (efs : List Expr) :
    ([∗list] k ↦ ef ∈ efs, plwp β d ∅ ⊥ (len + k) ⊤ ef (lwp.liftTerm (len + k) L.forkPost)) ⊢
      mupd β d ⊤ ⊤
        iprop([∗list] k ↦ ef ∈ efs, threadRun β d (k + len) ef (postFork Ψ L.forkPost len)) := by
  refine (BigSepL.bigSepL_mono fun {k ef} _ => ?_).trans (bigSepL_mupd _ ⊤ _)
  rw [threadRun_congr (postFork_ge (Nat.le_add_left len k)), Nat.add_comm k len]
  exact plwp_threadRun

/-- The threads after a step of `i` to `e₂` forking `efs`. -/
theorem threadsRun_step (tp : ThreadPool Expr) (i : ThreadId) (e₂ : Expr) (efs : List Expr) :
    ([∗list] k ↦ e ∈ tp.set i e₂, threadRun β d k e Ψ) ∗
        ([∗list] k ↦ ef ∈ efs,
          threadRun β d (k + tp.length) ef (postFork Ψ L.forkPost tp.length)) ⊢
      threadsRun β d (tp.set i e₂ ++ efs) (postFork Ψ L.forkPost tp.length) := by
  have h₁ := threadsRun_congr (β := β) (d := d) (tp := tp.set i e₂) (Ψ := Ψ)
    (Ψ' := postFork Ψ L.forkPost tp.length) fun j hj => postFork_lt (by simpa using hj)
  unfold threadsRun at h₁ ⊢
  rw [← h₁]
  refine Entails.trans ?_ BigSepL.bigSepL_append.mpr
  rw [List.length_set]

end Threads

/-! ## The history and the temporal interpretation -/

section History

theorem historyTInterp_wf (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyTInterp β d h n σ tp ⊢ ⌜h.length = n + 1 ∧ ∃ es, h[n]? = some (σ, tp, es)⌝ := by
  unfold historyTInterp historyInterp
  iintro ⟨⟨%⟨hlen, es, hlast⟩, -, -⟩, -⟩
  ipureintro
  exact ⟨hlen, es, List.getLast?_eq_getElem?_of_length hlen hlast⟩

/-- A stutter appends the current configuration, with no events, to the history. -/
theorem historyTInterp_stutter (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyTInterp β d h n σ tp ⊢ |==> historyTInterp β d (h ++ [(σ, tp, [])]) (n + 1) σ tp := by
  iintro H
  icases historyTInterp_step h n σ tp $$ H with ⟨Hs, Hk⟩
  iapply Hk
  rw [List.append_nil]
  iexact Hs

end History

/-! ## One step of the run -/

section Step

variable {Ψ : ThreadId → Val → iProp B GF}

/-- What `run_step` gives after the step from `n`: the system at `n + 1`, at which the threads
of the pool keep their postconditions and the forked threads get `forkPost`, the facts about the
obligations across the step, the fair run at `n + 1`, and the facts that safety needs. -/
def runStepPost (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (h : List (HistEntry Expr State Event)) (n : Nat) (τf : Nat → EventCfg Expr State Event)
    (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat)
    (tp : ThreadPool Expr) (Ψ : ThreadId → Val → iProp B GF) (Ω : Obligations) : iProp B GF :=
  iprop(∃ (σ' : State) (tp' : ThreadPool Expr) (es' : List Event) (g' : List MEvent) (v' : Nat)
      (Ω' : Obligations) (W' : Witnesses) (FW' : FairWitMap (Idx × FairWitness)),
    ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ (h ++ [(σ', tp', es')]) (n + 1) Ω' W' FW' ∧
      (τf n).cfg.NotStuck ∧ tp.length ≤ tp'.length⌝ ∗
    historyTInterp β d (h ++ [(σ', tp', es')]) (n + 1) σ' tp' ∗
    modelInterp g' v' Ω' W' FW' (n + 1) tp'.length (Cfg.Crashed (tp', σ')) ∗
    threadsRun β d tp' (postFork Ψ L.forkPost tp.length))

/-- One step of the judgment of a running thread: `lwp.step` at the empty context and the mask
`⊤`, from the fixed point of the judgment against the empty call specification. -/
theorem threadRun_step {i : ThreadId} {e₁ : Expr} (he : toVal e₁ = none) :
    threadRun β d i e₁ Ψ ⊢ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
      (tp : ThreadPool Expr), ⌜tp[i]? = some e₁⌝ →
      historyTInterp β d h n σ tp -∗ fupd β d ⊤ ∅ (mupdBase β d n iprop(
        ⌜Reducible (e₁, σ)⌝ ∗
        ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ) es (e₂, σ₂, efs)⌝ -∗
          mprog β d n tp.length (Cfg.Crashed (tp, σ))
            (Fairness.Assumptions.move (tp, σ) (tp.set i e₂ ++ efs, σ₂)) i
            (mphys β d n (n + 1) tp.length (tp.length + efs.length) (Cfg.Crashed (tp, σ))
              (Cfg.Crashed (tp.set i e₂ ++ efs, σ₂))
              (mupdBase β d (n + 1) (fupd β d ∅ ⊤ iprop(
                historyTInterp β d (h ++ [(σ₂, tp.set i e₂ ++ efs, es)]) (n + 1) σ₂
                  (tp.set i e₂ ++ efs) ∗
                plwp β d ∅ ⊥ i ⊤ e₂ (lwp.liftTerm i Ψ) ∗
                [∗list] k ↦ ef ∈ efs,
                  plwp β d ∅ ⊥ (tp.length + k) ⊤ ef
                    (lwp.liftTerm (tp.length + k) L.forkPost))))))) := by
  rw [threadRun_of_toVal_none he]
  refine (lwpPre_fp_of_toVal_none (W := plwpConf β d ∅ ⊥) (i := i) (E := ⊤)
    (Φ := lwp.liftTerm i Ψ) plwp_empty_fp he).1.trans ?_
  unfold lwp.step
  refine (forall_elim (EvContextOps.empty : Ectx)).trans ?_
  simp only [EvContext.fill_empty]
  iintro H %h %n %σ %tp %hi
  iapply H $$ %h %n %σ %tp %(Language.Context.fillEmpty) %hi

omit [InvIn GF U] [EvContext Expr Ectx] [TraceIn Expr State Event B] L
  [Fairness.Assumptions Idx Expr State] in
/-- `modelInterp_obligationsThreadActive`, keeping the model. -/
theorem obligationsThreadActive_keep {tp : ThreadPool Expr} {σ : State} {ρ : Cfg Expr State}
    (hρ : ρ = (tp, σ)) (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n : Nat) :
    doneTokens tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ⊢@{iProp B GF}
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ ⌜ObligationsThreadActive Ω ρ⌝ := by
  subst hρ
  exact (persistent_entails_left
    (modelInterp_obligationsThreadActive (ρ := (tp, σ)) rfl g v Ω W FW n)).trans
    (sep_mono_left sep_elim_right)

/-- The threads after a step of `i` to `e₂` forking `efs`, after the model updates of the
postconditions of the finished threads. -/
theorem threadsRun_after_step (tp : ThreadPool Expr) (i : ThreadId) (e₂ : Expr)
    (efs : List Expr) :
    (∀ y, threadRun β d i y Ψ -∗ [∗list] k ↦ z ∈ tp.set i y, threadRun β d k z Ψ) ∗
        plwp β d ∅ ⊥ i ⊤ e₂ (lwp.liftTerm i Ψ) ∗
        ([∗list] k ↦ ef ∈ efs,
          plwp β d ∅ ⊥ (tp.length + k) ⊤ ef (lwp.liftTerm (tp.length + k) L.forkPost)) ⊢
      mupd β d ⊤ ⊤ (threadsRun β d (tp.set i e₂ ++ efs) (postFork Ψ L.forkPost tp.length)) := by
  iintro ⟨HT, Hi, Hefs⟩
  imod plwp_threadRun $$ Hi with Hi
  imod forks_threadsRun (Ψ := Ψ) tp.length efs $$ Hefs with Hefs
  imodintro
  iapply threadsRun_step
  isplitl [HT Hi]
  · iapply HT $$ Hi
  · iexact Hefs

/-- A thread of the pool is stuck: impossible, its judgment proves it reducible. -/
theorem run_step_stuck {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State}
    {tp : ThreadPool Expr} {g : List MEvent} {v : Nat} {Ω : Obligations} {W : Witnesses}
    {FW : FairWitMap (Idx × FairWitness)} {i : ThreadId} {c' : Nat → Nat} {δ' : Idx → Nat}
    (hLb : OWitInvLb (fairMeasure c') Ω W) (hFLb : FairInvLb δ' FW)
    (hst : ∃ e, tp[i]? = some e ∧ PrimStep.Stuck (e, σ)) (P : iProp B GF) :
    historyTInterp β d h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      threadsRun β d tp Ψ ⊢ fupd β d ⊤ ⊤ P := by
  obtain ⟨e, he, hv, hirr⟩ := hst
  iintro ⟨HH, HM, HT⟩
  unfold threadsRun
  ihave Hi := BigSepL.bigSepL_lookup he $$ HT
  ihave Hi := threadRun_step hv $$ Hi
  imod Hi $$ %h %n %σ %tp %he HH with Hi
  imod Model.mupdBase_run n (fairMeasure c') (owitInvLbMonoFair_fairMeasure c')
    δ' _ $$ Hi %g %v %Ω %W %FW %tp.length %(Cfg.Crashed (tp, σ))
    %⟨hLb, hFLb⟩ HM with ⟨⟨%hred, -⟩, -⟩
  exact (Language.not_reducible_iff_irreducible.mpr hirr hred).elim

/-- The thread the schedule names is a value: the configuration stutters. -/
theorem run_step_done {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State}
    {tp : ThreadPool Expr} {g : List MEvent} {v : Nat} {Ω : Obligations} {W : Witnesses}
    {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat} {i : ThreadId}
    (hr : FairRunAt τf sched γ δ h n Ω W FW) (hlen : h.length = n + 1)
    (hnow : (τf n).cfg = (tp, σ)) (hi : sched n = i) (hns : (τf n).cfg.NotStuck)
    (hes : (τf (n + 1)).events = []) (hd : ThreadDone i (tp, σ) (τf (n + 1)).cfg) :
    historyTInterp β d h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      threadsRun β d tp Ψ ⊢ fupd β d ⊤ ⊤ (runStepPost β d h n τf sched γ δ tp Ψ Ω) := by
  obtain ⟨hsch, hcnt, hδ, hLb, hFLb, hh⟩ := hr
  obtain ⟨e, he, hv, hcfg⟩ := hd
  simp only at he hcfg
  have hFLb' : FairInvLb (fun f => δ f (n + 1)) FW := by
    have hu : Fairness.Assumptions.Ungranted (Idx := Idx) (τf n).cfg (τf (n + 1)).cfg := by
      rw [hnow, hcfg]
      exact Fairness.Assumptions.ungranted_stutter _
    exact hFLb.anti (Fairness.Assumptions.counter_le_of_ungranted hδ (Nat.zero_le n) hu)
  have hnext : τf (n + 1) = ((tp, σ), []) := Prod.ext hcfg hes
  have hna : (τf n).cfg.Inactive (sched n) := by
    rw [hnow, hi]
    exact .inr (.inl ⟨e, he, hv⟩)
  have hΨ : threadsRun β d tp (postFork Ψ L.forkPost tp.length) = threadsRun β d tp Ψ :=
    threadsRun_congr fun _ hj => postFork_lt hj
  iintro ⟨HH, HM, HT⟩
  icases persistent_entails_left (threadsRun_doneTokens tp) $$ HT with ⟨HT, #HD⟩
  icases obligationsThreadActive_keep hnow g v Ω W FW n $$ [$HD $HM] with ⟨HM, %hact⟩
  have hLb' := owitInvLb_step_inactive_turn hcnt hna hact hLb
  have hdrop := obligationsDrop_inactive hcnt hna hact
  imod historyTInterp_stutter h n σ tp $$ HH with HH
  imod modelInterp_step_pos g v Ω W FW n tp.length _ $$ HM with HM
  imodintro
  unfold runStepPost
  iexists σ, tp, [], g ++ [(n + 1, Ω)], v + 1, Ω, W, FW
  rw [hΨ]
  iframe HH HM HT
  ipureintro
  exact ⟨⟨Obligations.le_refl Ω, hdrop⟩,
    ⟨hsch, hcnt, hδ, hLb', hFLb', histTrace_snoc hh hlen hnext⟩, hns, Nat.le_refl _⟩

/-- The thread the schedule names steps, crashed or not: its judgment takes the step. -/
theorem run_step_step {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State}
    {tp : ThreadPool Expr} {g : List MEvent} {v : Nat} {Ω : Obligations} {W : Witnesses}
    {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat} {i : ThreadId}
    (hr : FairRunAt τf sched γ δ h n Ω W FW) (hlen : h.length = n + 1)
    (hnow : (τf n).cfg = (tp, σ)) (hi : sched n = i) (hns : (τf n).cfg.NotStuck)
    (hstep : ThreadStep i (tp, σ) (τf (n + 1)).events (τf (n + 1)).cfg) :
    historyTInterp β d h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      threadsRun β d tp Ψ ⊢ fupd β d ⊤ ⊤ (runStepPost β d h n τf sched γ δ tp Ψ Ω) := by
  obtain ⟨hsch, hcnt, hδ, hLb, hFLb, hh⟩ := hr
  obtain ⟨e₁, e₂, σ₂, efs, he₁, hprim, hcfg⟩ := hstep.inv
  simp only at he₁ hprim
  have hnext : τf (n + 1) = ((tp.set i e₂ ++ efs, σ₂), (τf (n + 1)).events) := Prod.ext hcfg rfl
  have hv₁ : toVal e₁ = none := Language.val_stuck hprim
  have hrel : ∀ f, (Fairness.Assumptions.move (tp, σ) (tp.set i e₂ ++ efs, σ₂) f).Rel (δ f n)
      (δ f (n + 1)) := by
    have h := Fairness.Assumptions.move_rel hδ (m := n) (Nat.zero_le n)
    simp only [Trace.map_seq] at h
    rwa [hnow, hcfg] at h
  have hγn := owitInvLbMonoFair_fairMeasure (γ n)
  have hγn1 := owitInvLbMonoFair_fairMeasure (γ (n + 1))
  iintro ⟨HH, HM, HT⟩
  icases persistent_entails_left (threadsRun_doneTokens tp) $$ HT with ⟨HT, #HD⟩
  unfold threadsRun
  icases BigSepL.bigSepL_insert_acc he₁ $$ HT with ⟨Hi, HT⟩
  ihave Hi := threadRun_step hv₁ $$ Hi
  imod Hi $$ %h %n %σ %tp %he₁ HH with Hi
  imod Model.mupdBase_run n (fairMeasure (γ n)) hγn (fun f => δ f n) _ $$
    Hi %g %v %Ω %W %FW %tp.length %(Cfg.Crashed (tp, σ)) %⟨hLb, hFLb⟩ HM
    with ⟨⟨%_, Hi⟩, %g₀, %v₀, %Ω₀, %W₀, %FW₀, %⟨hle₀, hLb₀, hFLb₀⟩, HM⟩
  icases Model.modelInterp_owitInv _ _ _ _ _ _ _ _ $$ HM with ⟨HM, %hI₀⟩
  icases obligationsThreadActive_keep hnow _ _ Ω₀ W₀ FW₀ n $$ [$HD $HM] with ⟨HM, %hact₀⟩
  ispecialize Hi $$ %(τf (n + 1)).events %e₂ %σ₂ %efs %hprim
  imod Model.mprog_run n tp.length _ _ i (fun f => δ f n) (fun f => δ f (n + 1)) hrel _
    $$ Hi %(g ++ g₀) %(v + v₀) %Ω₀ %W₀ %FW₀ %hFLb₀ HM with ⟨%Ω₂, %hprog, Hk⟩
  obtain ⟨W₂, hW₂, hI₂, hLb₂⟩ := mprog_exists_step hi hact₀ hI₀ hLb₀ hcnt hprog
  imod Hk $$ %W₂ %(⟨hW₂, hI₂⟩) with ⟨%FW₂, %hFLb₂, HM, Hi⟩
  icases obligationsThreadActive_keep hnow _ _ Ω₂ W₂ FW₂ n $$ [$HD $HM] with ⟨HM, %hact₂⟩
  imod Model.mphys_run n (n + 1) tp.length (tp.length + efs.length) _ _
    (fairMeasure (γ (n + 1))) hγn1 (fun f => δ f (n + 1)) _ $$ Hi %_ %_ %Ω₂ %W₂ %FW₂
    %⟨hLb₂, hFLb₂⟩ HM with ⟨Hi, %g₃, %v₃, %Ω₃, %W₃, %FW₃, %⟨hle₃, hLb₃, hFLb₃⟩, HM⟩
  imod Model.mupdBase_run (n + 1) (fairMeasure (γ (n + 1))) hγn1 (fun f => δ f (n + 1))
    _ $$ Hi %_ %_ %Ω₃ %W₃ %FW₃ %(tp.length + efs.length) %_ %⟨hLb₃, hFLb₃⟩ HM
    with ⟨Hi, %g₄, %v₄, %Ω₄, %W₄, %FW₄, %⟨hle₄, hLb₄, hFLb₄⟩, HM⟩
  imod Hi with ⟨HH, Hi, Hefs⟩
  ihave Hth := threadsRun_after_step tp i e₂ efs $$ [HT Hi Hefs]
  · iframe HT Hi Hefs
  imod mupd_modelInterp_run (fairMeasure (γ (n + 1))) hγn1 (fun f => δ f (n + 1)) ⊤ ⊤
    (h ++ [(σ₂, tp.set i e₂ ++ efs, (τf (n + 1)).events)]) (n + 1) σ₂ (tp.set i e₂ ++ efs) _ _ Ω₄
    W₄ FW₄ _ _ _ hLb₄
    hFLb₄ $$ Hth HH HM with ⟨HT, HH, %g₅, %v₅, %Ω₅, %W₅, %FW₅, %⟨hle₅, hLb₅, hFLb₅⟩, HM⟩
  imodintro
  unfold runStepPost
  iexists σ₂, tp.set i e₂ ++ efs, (τf (n + 1)).events, _, _, Ω₅, W₅, FW₅
  rw [show (tp.set i e₂ ++ efs).length = tp.length + efs.length by simp]
  iframe HH HM HT
  ipureintro
  have hle₃₅ := Obligations.le_trans hle₃ (Obligations.le_trans hle₄ hle₅)
  exact ⟨⟨Obligations.le_trans hle₀
      (Obligations.le_trans (Obligations.condProgress_le hprog) hle₃₅),
    obligationsDrop_step hi hcnt hle₀ hprog hle₃₅ hact₂⟩,
    ⟨hsch, hcnt, hδ, hLb₅, hFLb₅, histTrace_snoc hh hlen hnext⟩, hns, by omega⟩

/-- **One step of the run**: from the system at `n` on a fair run, the system at `n + 1` with the
facts about the step (`runStepPost`). -/
theorem run_step {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State}
    {tp : ThreadPool Expr} {g : List MEvent} {v : Nat} {Ω : Obligations} {W : Witnesses}
    {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}
    (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    historyTInterp β d h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      threadsRun β d tp Ψ ⊢ fupd β d ⊤ ⊤ (runStepPost β d h n τf sched γ δ tp Ψ Ω) := by
  iintro ⟨HH, HM, HT⟩
  icases persistent_entails_left (historyTInterp_wf h n σ tp) $$ HH with
    ⟨HH, %⟨hlen, es, hlast⟩⟩
  have hnow : (τf n).cfg = (tp, σ) := by rw [hr.hist n σ tp es hlast]
  by_cases hns : (τf n).cfg.NotStuck
  case neg =>
    rw [hnow] at hns
    simp only [Cfg.NotStuck, Classical.not_forall] at hns
    obtain ⟨j, e, he, hst⟩ := hns
    iapply run_step_stuck hr.owit hr.fair ⟨e, he, Language.not_not_suck.mp hst⟩
    iframe HH HM HT
  have hts := (schedule_iff.mp hr.schedule) n (Nat.zero_le n)
  simp only [EventCfg.step_def, TraceStep, hnow] at hts
  rcases hts with hs | ⟨hes, hd | hst⟩
  · iapply run_step_step hr hlen hnow rfl hns hs
    iframe HH HM HT
  · iapply run_step_done hr hlen hnow rfl hns hes hd
    iframe HH HM HT
  · obtain ⟨e, he, hst, -⟩ := hst
    iapply run_step_stuck hr.owit hr.fair ⟨e, he, hst⟩
    iframe HH HM HT

end Step

end Lantana
