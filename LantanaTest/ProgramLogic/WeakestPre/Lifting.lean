/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.Lifting
public import NoStepIndex.ProofMode.Invariants

/-! # Tests of the lifting lemmas with the bill presented after the step

`glwp_lift_step_nodes_si_late`, and the shape of Iris-Lean's `wp_lift_step`
(`glwp_lift_step_nodes_fupd`, `glwp_lift_step_fupd`), over a language with a worker that crashes
while the state is `false`, a killer, a reviver, and a thread that forks a finished thread and
emits an event. The base is closed, as in `LantanaTest/ProgramLogic/WeakestPre/Lang.lean`. The
state interpretation is a ledger that holds the empty bill of every thread of the pool: a step
takes the stepping thread's bill out before the step and puts it back after, and a fork puts the
forked thread's bill in. An invariant is opened around a step at any base, where `iinv` is found.
See `Lantana/ProgramLogic/WeakestPre/Lifting.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.WeakestPre.Lifting

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Ordinals (Ordinal)

/-! ## The language -/

/-- The expressions: a worker with `n` steps of work left, the killer, the reviver, a thread that
forks, the value. -/
inductive Exp where
  | work (n : Nat)
  | kill
  | revive
  | spawn
  | ret
  deriving DecidableEq

/-- The state: the worker is alive. -/
abbrev St := Bool

/-- The steps of a thread, with their events and forked threads. -/
inductive Step : Exp → St → List Unit → Exp → St → List Exp → Prop where
  /-- The worker works. -/
  | work (n : Nat) : Step (.work (n + 1)) true [] (.work n) true []
  /-- The worker finishes. -/
  | finish : Step (.work 0) true [] .ret true []
  /-- A crashed worker loops. -/
  | idle (n : Nat) : Step (.work n) false [] (.work n) false []
  /-- The killer kills. -/
  | kill (b : St) : Step .kill b [] .ret false []
  /-- The killer gives up. -/
  | giveUp (b : St) : Step .kill b [] .ret b []
  /-- The reviver revives. -/
  | revive (b : St) : Step .revive b [] .ret true []
  /-- A thread forks a finished thread, with an event. -/
  | spawn (b : St) : Step .spawn b [()] .ret b [.ret]

/-- The value of an expression: `ret` is the only one. -/
def Exp.toVal : Exp → Option Unit
  | .ret => some ()
  | _ => none

/-- The language of the crash example. -/
instance instLanguage : Language Exp St Unit Unit where
  primStep | (e, σ), es, (e', σ', efs) => Step e σ es e' σ' efs
  toVal := Exp.toVal
  ofVal _ := .ret
  coe_of_toVal_eq_some {e _} h := by cases e <;> first | rfl | cases h
  toVal_coe _ := rfl
  val_stuck h := by cases h <;> rfl

/-- The trivial evaluation contexts. -/
instance instEvContext : EvContext Exp Unit where
  empty := ()
  comp _ _ := ()
  fill _ e := e
  fill_empty _ := rfl
  fill_comp _ _ _ := rfl
  fill_inj h := h

/-- The worker is crashed while the state is `false`. -/
instance instCrash : Crash Exp St Unit Unit where
  crashed e σ := (∃ n, e = .work n) ∧ σ = false
  crashed_not_val := by
    rintro _ _ ⟨⟨n, rfl⟩, -⟩
    rfl

/-- The language declares no fairness assumption. -/
instance instAssumptions : Fairness.Assumptions Empty Exp St := ⟨nofun, nofun⟩

theorem fill_eq (K : Unit) (e : Exp) : EvContext.fill K e = e := rfl

theorem primStep_iff {e e' : Exp} {σ σ' : St} {es : List Unit} {efs : List Exp} :
    PrimStep.primStep (e, σ) es (e', σ', efs) ↔ Step e σ es e' σ' efs :=
  .rfl

/-- The worker can always step. -/
theorem reducible_work (n : Nat) (σ : St) : PrimStep.Reducible (Exp.work n, σ) := by
  cases σ
  · exact ⟨[], .work n, false, [], .idle n⟩
  · cases n
    · exact ⟨[], .ret, true, [], .finish⟩
    · exact ⟨[], .work _, true, [], .work _⟩

/-! ## Crashed threads -/

theorem crashed_cfg_iff {tp : ThreadPool Exp} {σ : St} {j : ThreadId} :
    Cfg.Crashed (tp, σ) j ↔ (∃ n, tp[j]? = some (.work n)) ∧ σ = false := by
  constructor
  · rintro ⟨e, he, ⟨n, rfl⟩, hσ⟩
    exact ⟨⟨n, he⟩, hσ⟩
  · rintro ⟨⟨n, hn⟩, hσ⟩
    exact ⟨_, hn, ⟨n, rfl⟩, hσ⟩

/-- While the worker is alive, no thread is crashed. -/
theorem not_crashed_true (tp : ThreadPool Exp) (j : ThreadId) : ¬ Cfg.Crashed (tp, true) j :=
  fun h => Bool.noConfusion (crashed_cfg_iff.mp h).2

/-- A step of the worker keeps the statuses: alive, nobody is crashed; crashed, it loops. -/
theorem keepsCrashed_work (i : ThreadId) (n : Nat) : KeepsCrashed i (Exp.work n) := by
  intro K tp σ₁ es e₂ σ₂ efs _ hi hstep
  rw [fill_eq] at hi ⊢
  cases hstep with
  | work n =>
    exact Cfg.crashed_eq_of_iff fun j =>
      ⟨fun h => (not_crashed_true _ j h).elim, fun h => (not_crashed_true _ j h).elim⟩
  | finish =>
    exact Cfg.crashed_eq_of_iff fun j =>
      ⟨fun h => (not_crashed_true _ j h).elim, fun h => (not_crashed_true _ j h).elim⟩
  | idle n =>
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
    rw [← heq, List.set_getElem_self hlt, List.append_nil]

/-- The step of `spawn` keeps the statuses: neither it nor the thread it forks is a worker. -/
theorem keepsCrashed_spawn (i : ThreadId) : KeepsCrashed i Exp.spawn := by
  intro K tp σ₁ es e₂ σ₂ efs _ hi hstep
  rw [fill_eq] at hi ⊢
  cases hstep with
  | spawn b =>
    refine Cfg.crashed_eq_of_iff fun j => ?_
    simp only [crashed_cfg_iff]
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    by_cases hj : j < tp.length
    · rw [List.getElem?_append_left (by simpa using hj)]
      by_cases hij : i = j
      · subst hij
        rw [List.getElem?_set_self hlt, hi]
        simp
      · rw [List.getElem?_set_ne hij]
    · rw [List.getElem?_append_right (by simpa using hj),
        List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      simp only [List.getElem?_singleton]
      split <;> simp

/-! ## The ledger, at any base with the cells of the model -/

section Ledger

variable {B : Type 2} [UCMRA B] [ModelIn Empty B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The ledger of a pool: the bill of every thread, empty. -/
def ledger (tp : ThreadPool Exp) : iProp B GF := iprop([∗list] j ↦ _e ∈ tp, thCarriers j ∅)

/-- The parameters of a program of the language: the ledger with no more events than threads,
and the postcondition `True` of forked threads. -/
instance instLProgramG : LProgramG B GF Exp St Unit Unit where
  stateInterp _ es tp := iprop(⌜es.length ≤ tp.length⌝ ∗ ledger tp)
  forkPost _ _ := iprop(True)

theorem forkPost_eq (j : ThreadId) (v : Unit) :
    (forkPost (Expr := Exp) (State := St) j v : iProp B GF) = iprop(True) :=
  rfl

theorem stateInterp_eq (σ : St) (es : List Unit) (tp : ThreadPool Exp) :
    (stateInterp σ es tp : iProp B GF) = iprop(⌜es.length ≤ tp.length⌝ ∗ ledger tp) :=
  rfl

/-- The bill of a thread of the pool comes out of the ledger, and goes back after a step of the
thread. -/
theorem ledger_acc {tp : ThreadPool Exp} {i : ThreadId} {e : Exp} (hi : tp[i]? = some e) :
    ledger (B := B) (GF := GF) tp ⊢
      thCarriers i ∅ ∗ ∀ e', thCarriers i ∅ -∗ ledger (tp.set i e') := by
  unfold ledger
  exact (BigSepL.bigSepL_lookup_acc hi).mp

/-- A forked thread's bill joins the ledger. -/
theorem ledger_snoc (tp : ThreadPool Exp) (e : Exp) :
    ledger (B := B) (GF := GF) tp ∗ thCarriers tp.length ∅ ⊢ ledger (tp ++ [e]) := by
  unfold ledger
  exact BigSepL.bigSepL_snoc.mpr

end Ledger

/-! ## The base -/

/-- The base of the tests: the cells of the model, with no fairness assumption, and those of the
trace layer of the language. -/
def Base : Type 2 := ModelR Empty × TraceR Exp St Unit

/-- Found in one step. -/
instance Base.instUCMRA : UCMRA Base := by unfold Base; infer_instance

/-- The cells of the model in the base. -/
instance Base.modelIn : ModelIn Empty Base := by unfold Base; infer_instance

/-- The cells of the trace layer in the base. -/
instance Base.traceIn : TraceIn Exp St Unit Base := by unfold Base; infer_instance

/-! ## The steps -/

section Steps

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}
  {J : LCallSpec Base GF Exp Unit} {r g : LConf Base GF Exp Unit → iProp Base GF} {i : ThreadId}
  {E : NSet Name}

/-- A step of the reviver by `glwp_lift_step_nodes_si_late`: its bill comes out of the ledger
before the step and goes back after; it hands in no node and drops the worker's. -/
example : ⊢ glwp β d J r g i E Exp.revive (fun _ => iprop(True)) := by
  iapply glwp_lift_step_nodes_si_late rfl
  iintro %K %σ₁ %es %tp %_ %hi Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hes, Hl⟩
  icases ledger_acc hi $$ Hl with ⟨HD, Hl⟩
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨[], .ret, true, [], .revive σ₁⟩
  iintro %es' %e₂ %σ₂ %efs %hstep
  rcases primStep_iff.mp hstep with _ | _ | _ | _ | _ | b | _
  ihave Hc := Fair.counts_none (B := Base) (GF := GF) (Idx := Empty)
  imodintro
  iexists ∅, ∅
  iframe HD
  isplitr
  · ileft
    isplitr
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  iexists ∅, ∅, fun _ => none
  iframe Hc
  isplitr
  · ipureintro
    exact nofun
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HD - - - -
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero]
  isplitl [Hl HD]
  · isplitr
    · ipureintro
      simpa using hes
    · iapply Hl $$ HD
  iapply mupd_intro
  isplitr
  · iapply Th.nodes_none
    exact fun j _ h => not_crashed_true _ j h.2
  iintro -
  iapply mupd_fupd_left
  imod Hclose
  imodintro
  iapply mupd_intro
  isplitl
  · iapply glwp_value (v := ())
    itrivial
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-- A step of the worker by `glwp_lift_step_nodes_fupd`: alive, it pays its bill from the ledger;
crashed, it steps for free. -/
example (n : Nat) :
    (∀ m, glwp β d J g g i E (Exp.work m) (fun _ => iprop(True))) ⊢
      glwp β d J r g i E (Exp.work n) (fun _ => iprop(True)) := by
  iintro Hk
  iapply glwp_lift_step_nodes_fupd rfl
  iintro %K %σ₁ %es %tp %hK %hi Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hes, Hl⟩
  icases ledger_acc hi $$ Hl with ⟨HD, Hl⟩
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact reducible_work n σ₁
  iintro %es' %e₂ %σ₂ %efs %hstep
  have hkeep := keepsCrashed_work i n K tp σ₁ es' e₂ σ₂ efs hK hi hstep
  obtain ⟨rfl, rfl, he₂⟩ : es' = [] ∧ efs = [] ∧ ((∃ m, e₂ = .work m) ∨ e₂ = .ret) := by
    cases primStep_iff.mp hstep <;> simp
  ihave Hc := Fair.counts_none (B := Base) (GF := GF) (Idx := Empty)
  imodintro
  iexists ∅, ∅
  iframe HD
  isplitr
  · cases σ₁
    · iright
      ipureintro
      exact ⟨crashed_cfg_iff.mpr ⟨⟨n, hi⟩, rfl⟩, rfl⟩
    · ileft
      isplitr
      · iapply Obl.fuels_empty
      · ipureintro
        rfl
  iexists ∅, ∅, fun _ => none
  iframe Hc
  isplitr
  · ipureintro
    exact nofun
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HD - - - -
  imod Hclose
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero] at hkeep ⊢
  isplitl [Hl HD]
  · isplitr
    · ipureintro
      simpa using hes
    · iapply Hl $$ HD
  iapply Th.nodes_unchanged _ hkeep
  imodintro
  isplitl
  · rcases he₂ with ⟨m, rfl⟩ | rfl
    · iapply Hk
    · iapply glwp_value (v := ())
      itrivial
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-- A step of `spawn` by `glwp_lift_step_fupd`: the ledger receives the forked thread's bill, and
the forked thread terminates with its running handle and its children. -/
example : ⊢ glwp β d J r g i E Exp.spawn (fun _ => iprop(True)) := by
  iapply glwp_lift_step_fupd rfl (keepsCrashed_spawn i)
  iintro %K %σ₁ %es %tp %_ %hi Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hes, Hl⟩
  icases ledger_acc hi $$ Hl with ⟨HD, Hl⟩
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨[()], .ret, σ₁, [.ret], .spawn σ₁⟩
  iintro %es' %e₂ %σ₂ %efs %hstep
  rcases primStep_iff.mp hstep with _ | _ | _ | _ | _ | _ | b
  imodintro
  isplitr
  · ipureintro
    exact nofun
  iexists ∅
  iframe HD
  isplitr
  · iapply Obl.fuels_empty
  iexists ∅
  isplitr
  · iapply Wit.layers_empty
  iintro HD - Hforks
  imod Hclose
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.length_singleton, List.range_one]
  icases BigSepL.bigSepL_singleton.mp $$ Hforks with ⟨Ha, Hkids, Hb⟩
  isplitl [Hl HD Hb]
  · isplitr
    · ipureintro
      simpa using hes
    · iapply ledger_snoc
      rw [List.length_set]
      iframe Hb
      iapply Hl $$ HD
  isplitr
  · iapply glwp_value (v := ())
    itrivial
  iapply BigSepL.bigSepL_singleton.mpr
  iapply glwp_value_mupd (v := ())
  imod Th.terminate (β := β) (d := d) ⊤ (tp.length + 0) $$ Ha Hkids with Hd
  iapply mupd_intro
  rw [lwp.liftTerm, forkPost_eq]
  iframe Hd

end Steps

/-! ## An invariant opened around a step, at any base

At the closed base, instance search for `iinv` exceeds the default `synthInstance.maxSize`, as in
`LantanaTest/Lib/Libraries.lean`; the rules of the invariants do not depend on the base. -/

section General

variable {B : Type 2} [UCMRA B] [ModelIn Empty B] [TraceIn Exp St Unit B]
  {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U] [NativeLabel U]
  {β : Bound Ordinal.{2}} {D : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF}
  [ReadsNative D] {J : LCallSpec B GF Exp Unit} {r g : LConf B GF Exp Unit → iProp B GF}
  {i : ThreadId} {E : NSet Name}

/-- A step of the reviver in the shape of Iris-Lean's `wp_lift_step`: an invariant is opened
before the step and closed in the update that returns the state interpretation. -/
example (N : Namespace) (P : iProp B GF) [Persistent P] {t : Ordinal.{2}} [HasRank P t]
    [RankIn t β] (hN : ↑N ⊆ E) :
    invP ↑N P ⊢ glwp β (dec D) J r g i E Exp.revive (fun _ => P) := by
  iintro #Hinv
  iapply glwp_lift_step_nodes_fupd rfl
  iintro %K %σ₁ %es %tp %_ %hi Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hes, Hl⟩
  icases ledger_acc hi $$ Hl with ⟨HD, Hl⟩
  iinv Hinv with #HP Hclose
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose'
  isplitr
  · ipureintro
    exact ⟨[], .ret, true, [], .revive σ₁⟩
  iintro %es' %e₂ %σ₂ %efs %hstep
  rcases primStep_iff.mp hstep with _ | _ | _ | _ | _ | b | _
  ihave Hc := Fair.counts_none (B := B) (GF := GF) (Idx := Empty)
  imodintro
  iexists ∅, ∅
  iframe HD
  isplitr
  · ileft
    isplitr
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  iexists ∅, ∅, fun _ => none
  iframe Hc
  isplitr
  · ipureintro
    exact nofun
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HD - - - -
  imod Hclose'
  imod Hclose $$ HP
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero]
  isplitl [Hl HD]
  · isplitr
    · ipureintro
      simpa using hes
    · iapply Hl $$ HD
  isplitr
  · iapply Th.nodes_none
    exact fun j _ h => not_crashed_true _ j h.2
  iintro -
  imodintro
  isplitl
  · iapply glwp_value (v := ())
    iexact HP
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

end General

end LantanaTest.ProgramLogic.WeakestPre.Lifting
