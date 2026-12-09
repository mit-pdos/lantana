/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Lifting
public import Lantana.Trace.TemporalFormulaRules

/-! Tests for the lifting lemmas with the bill presented after the step,
`lwp_lift_step_gen_si_late`, and in the shape of Iris-Lean's `wp_lift_step`,
`lwp_lift_step_gen_fupd` and `lwp_lift_step_fupd`; and the axioms of their forms
`lwp_lift_step_gen_si_late_mupd` and `lwp_lift_step_gen_fupd_mupd`.

The language is a copy of the crash test's (`LantanaTest.Crash.Lang`: a worker, a killer and a
reviver over the boolean state "the worker is alive") with a thread `spawn` that forks a finished
thread and emits an event. The state interpretation is a ledger that holds the bill of every
thread of the pool, empty, with the fact that there are no more events than threads: each step
takes the stepping thread's bill out of it before the step and puts it back after, and a fork
puts the forked thread's bill in. -/

@[expose] public noncomputable section

namespace LantanaTest.LiftingShapes

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana
open NoStepIndex (HasRank)
open Iris.ProgramLogic (toVal Language PrimStep EvContext)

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
instance : Fairness.Assumptions Empty Exp St := ⟨nofun, nofun⟩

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
theorem keepsCrashed_work (i : ThreadId) (n : Nat) :
    KeepsCrashed (Ectx := Unit) i (Exp.work n) := by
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
theorem keepsCrashed_spawn (i : ThreadId) : KeepsCrashed (Ectx := Unit) i Exp.spawn := by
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

/-! ## The ledger -/

section Ledger
variable {GF : WorldSig} [ModelGS Empty GF]

/-- The ledger of a pool: the bill of every thread, empty. -/
def ledger (tp : ThreadPool Exp) : IProp GF := iprop([∗list] j ↦ _e ∈ tp, thCarriers j ∅)

/-- The state interpretation: the ledger, and no more events than threads. -/
instance instStateInterp : StateInterp Exp St Unit GF :=
  ⟨fun _ es tp => iprop(⌜es.length ≤ tp.length⌝ ∗ ledger tp)⟩

/-- The program logic of the language: forked threads have the postcondition `True`. -/
instance instLantanaGS [TemporalGS Exp St Unit GF] : LantanaGS Exp St Unit Unit GF where
  toTemporalGS := inferInstance
  toStateInterp := instStateInterp
  forkPost _ _ := iprop(True)

theorem forkPost_eq [TemporalGS Exp St Unit GF] (j : ThreadId) (v : Unit) :
    LantanaGS.forkPost (GF := GF) Exp St j v = iprop(True) :=
  rfl

theorem stateInterp_eq (σ : St) (es : List Unit) (tp : ThreadPool Exp) :
    stateInterp (GF := GF) σ es tp = iprop(⌜es.length ≤ tp.length⌝ ∗ ledger tp) :=
  rfl

/-- The bill of a thread of the pool comes out of the ledger, and goes back after a step of the
thread. -/
theorem ledger_acc {tp : ThreadPool Exp} {i : ThreadId} {e : Exp} (hi : tp[i]? = some e) :
    ledger (GF := GF) tp ⊢ thCarriers i ∅ ∗ ∀ e', thCarriers i ∅ -∗ ledger (tp.set i e') := by
  unfold ledger
  exact (BigSepL.bigSepL_lookup_acc hi).mp

/-- A forked thread's bill joins the ledger. -/
theorem ledger_snoc (tp : ThreadPool Exp) (e : Exp) :
    ledger (GF := GF) tp ∗ thCarriers tp.length ∅ ⊢ ledger (tp ++ [e]) := by
  unfold ledger
  exact BigSepL.bigSepL_snoc.mpr

end Ledger

/-! ## The steps -/

section Steps
variable {GF : WorldSig} [InvGS GF] [InvDomain GF] [ModelGS Empty GF] [TemporalGS Exp St Unit GF]
  [TemporalInterp Exp St Unit GF] {i : ThreadId} {E : CoPset}

/-- A step of the reviver, which may recover the worker, by `lwp_lift_step_gen_si_late`: its
bill comes out of the ledger before the step and goes back after; it hands in no node and drops
the worker's. -/
example : ⊢@{IProp GF} lWP Exp.revive @ i; E {{ fun _ => iprop(True) }} := by
  iapply lwp_lift_step_gen_si_late rfl
  iintro %K %σ₁ %es %tp %_ %hi Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hes, Hl⟩
  icases ledger_acc hi $$ Hl with ⟨HG, Hl⟩
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨[], .ret, true, [], .revive σ₁⟩
  iintro %es' %e₂ %σ₂ %efs %hstep
  rcases primStep_iff.mp hstep with _ | _ | _ | _ | _ | b | _
  imod Fair.counts_none (GF := GF) (Idx := Empty) with Hc
  imodintro
  iexists ∅, ∅
  iframe HG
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
  iintro HG - - - -
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero]
  isplitl [Hl HG]
  · isplitr
    · ipureintro
      simpa using hes
    · iapply Hl $$ HG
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
  · iapply (lwp_value_mupd_of_toVal rfl).mpr
    iapply mupd_intro
    itrivial
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-- A step of the worker by `lwp_lift_step_gen_fupd`: alive, it pays its bill from the ledger;
crashed, it steps for free. -/
example (n : Nat) :
    (∀ m, lWP (Exp.work m) @ i; E {{ fun _ => iprop(True) }}) ⊢@{IProp GF}
      lWP (Exp.work n) @ i; E {{ fun _ => iprop(True) }} := by
  iintro Hk
  iapply lwp_lift_step_gen_fupd rfl
  iintro %K %σ₁ %es %tp %hK %hi Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hes, Hl⟩
  icases ledger_acc hi $$ Hl with ⟨HG, Hl⟩
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact reducible_work n σ₁
  iintro %es' %e₂ %σ₂ %efs %hstep
  have hkeep := keepsCrashed_work i n K tp σ₁ es' e₂ σ₂ efs hK hi hstep
  obtain ⟨rfl, rfl, he₂⟩ : es' = [] ∧ efs = [] ∧ ((∃ m, e₂ = .work m) ∨ e₂ = .ret) := by
    cases primStep_iff.mp hstep <;> simp
  imod Fair.counts_none (GF := GF) (Idx := Empty) with Hc
  imodintro
  iexists ∅, ∅
  iframe HG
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
  iintro HG - - - -
  imod Hclose
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero] at hkeep ⊢
  isplitl [Hl HG]
  · isplitr
    · ipureintro
      simpa using hes
    · iapply Hl $$ HG
  iapply Th.nodes_unchanged _ hkeep
  imodintro
  isplitl
  · rcases he₂ with ⟨m, rfl⟩ | rfl
    · iapply Hk
    · iapply (lwp_value_mupd_of_toVal rfl).mpr
      iapply mupd_intro
      itrivial
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-- A step of `spawn` by `lwp_lift_step_fupd`: the ledger receives the forked thread's bill, and
the forked thread terminates with its running handle and its children. -/
example : ⊢@{IProp GF} lWP Exp.spawn @ i; E {{ fun _ => iprop(True) }} := by
  iapply lwp_lift_step_fupd rfl (keepsCrashed_spawn i)
  iintro %K %σ₁ %es %tp %_ %hi Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hes, Hl⟩
  icases ledger_acc hi $$ Hl with ⟨HG, Hl⟩
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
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
  iframe HG
  isplitr
  · iapply Obl.fuels_empty
  iexists ∅
  isplitr
  · iapply Wit.layers_empty
  iintro HG - Hforks
  imod Hclose
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.length_singleton, List.range_one]
  icases BigSepL.bigSepL_singleton.mp $$ Hforks with ⟨Ha, Hkids, Hb⟩
  isplitl [Hl HG Hb]
  · isplitr
    · ipureintro
      simpa using hes
    · iapply ledger_snoc
      rw [List.length_set]
      iframe Hb
      iapply Hl $$ HG
  isplitr
  · iapply (lwp_value_mupd_of_toVal rfl).mpr
    iapply mupd_intro
    itrivial
  iapply BigSepL.bigSepL_singleton.mpr
  iapply (lwp_value_mupd_of_toVal rfl).mpr
  imod Th.terminate ⊤ (tp.length + 0) $$ Ha Hkids with Hd
  iapply mupd_intro
  rw [lwp.liftTerm, forkPost_eq]
  iframe Hd

/-- A step of the reviver in the shape of Iris-Lean's `wp_lift_step`: an invariant is opened with
`iinv` before the step and closed after it, in the update that returns the state
interpretation. -/
example [FullDomain GF] (N : Namespace) (P : IProp GF) [Persistent P] {t : GF.I} [HasRank P t]
    (hN : ↑N ⊆ E) :
    inv N P ⊢ lWP Exp.revive @ i; E {{ fun _ => P }} := by
  iintro #Hinv
  iapply lwp_lift_step_gen_fupd rfl
  iintro %K %σ₁ %es %tp %_ %hi Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hes, Hl⟩
  icases ledger_acc hi $$ Hl with ⟨HG, Hl⟩
  iinv Hinv with #HP Hclose
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  isplitr
  · ipureintro
    exact ⟨[], .ret, true, [], .revive σ₁⟩
  iintro %es' %e₂ %σ₂ %efs %hstep
  rcases primStep_iff.mp hstep with _ | _ | _ | _ | _ | b | _
  imod Fair.counts_none (GF := GF) (Idx := Empty) with Hc
  imodintro
  iexists ∅, ∅
  iframe HG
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
  iintro HG - - - -
  imod Hclose'
  imod Hclose $$ [] with -
  · iexact HP
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero]
  isplitl [Hl HG]
  · isplitr
    · ipureintro
      simpa using hes
    · iapply Hl $$ HG
  isplitr
  · iapply Th.nodes_none
    exact fun j _ h => not_crashed_true _ j h.2
  iintro -
  imodintro
  isplitl
  · iapply (lwp_value_mupd_of_toVal rfl).mpr
    iapply mupd_intro
    iexact HP
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

end Steps

/-! ## A model update across the mask -/

section Always
variable {GF : WorldSig} [InvGS GF] [InvDomain GF] [ModelGS Empty GF] [TemporalGS Exp St Unit GF]
  {i : ThreadId}
  {E : CoPset}

/-- The state interpretation of the language holds no invariant. -/
instance instStateInterpRank : StateInterpRank Exp St Unit GF :=
  ⟨fun _ _ _ => by
    change HasRank iprop(⌜_⌝ ∗ ledger _) _
    unfold ledger
    infer_instance⟩

/-- A step of the reviver by `lwp_lift_step_gen_si_late` with an invariant opened before the
step: after it, at the empty mask, the model update that restores the mask registers `P` as an
`alwaysI`, and the record goes into the invariant, which is then closed. -/
example [FullDomain GF] (N M : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (hN : ↑N ⊆ E) :
    inv N iprop(emp ∨ alwaysI (Expr := Exp) (State := St) M P) ⊢
      P -∗ lWP Exp.revive @ i; E {{ fun _ => iprop(True) }} := by
  iintro #Hinv HP
  iapply lwp_lift_step_gen_si_late rfl
  iintro %K %σ₁ %es %tp %_ %hi Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hes, Hl⟩
  icases ledger_acc hi $$ Hl with ⟨HG, Hl⟩
  iinv Hinv with - Hclose
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  isplitr
  · ipureintro
    exact ⟨[], .ret, true, [], .revive σ₁⟩
  iintro %es' %e₂ %σ₂ %efs %hstep
  rcases primStep_iff.mp hstep with _ | _ | _ | _ | _ | b | _
  imod Fair.counts_none (GF := GF) (Idx := Empty) with Hc
  imodintro
  iexists ∅, ∅
  iframe HG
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
  iintro HG - - - -
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero]
  isplitl [Hl HG]
  · isplitr
    · ipureintro
      simpa using hes
    · iapply Hl $$ HG
  iapply mupd_intro
  isplitr
  · iapply Th.nodes_none
    exact fun j _ h => not_crashed_true _ j h.2
  iintro -
  imod alwaysI_alloc (E := ∅) (N := M) $$ HP with #HA
  imod Hclose'
  imod Hclose $$ [] with -
  · iright
    iexact HA
  imodintro
  isplitl
  · iapply (lwp_value_mupd_of_toVal rfl).mpr
    iapply mupd_intro
    itrivial
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

end Always

/-! The lifting lemmas tested here, their forms `_mupd`, and `lwp_lift_step_gen_si` depend only on
the standard axioms. -/

/--
info: 'Lantana.lwp_lift_step_gen_si_late' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_lift_step_gen_si_late

/--
info: 'Lantana.lwp_lift_step_gen_si' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_lift_step_gen_si

/--
info: 'Lantana.lwp_lift_step_gen_fupd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_lift_step_gen_fupd

/--
info: 'Lantana.lwp_lift_step_fupd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_lift_step_fupd

/--
info: 'Lantana.lwp_lift_step_gen_si_late_mupd' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.lwp_lift_step_gen_si_late_mupd

/--
info: 'Lantana.lwp_lift_step_gen_fupd_mupd' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.lwp_lift_step_gen_fupd_mupd

end LantanaTest.LiftingShapes
