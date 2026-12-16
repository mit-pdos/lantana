/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Prelude.Ids
public import Lantana.Temporal
public import Lantana.ProgramLogic.Language

/-! # Configurations, thread steps, runs, and Lantana's language as a thread system

`Cfg`, the step of a thread `ThreadStep` and the trace step `TraceStep`, indexed by the events
they emit; the positions of a run `EventCfg` and the events so far `Trace.events`; the stuck,
crashed and active threads of a configuration (`Cfg.NotStuck`, `Cfg.Crashed`, `Cfg.Active`); the
thread-system instances of runs and of configurations, the convexity of activity
(`Cfg.active_convex`) and fair scheduling as weak fairness (`Cfg.sched_strongFair_iff_weakFair`).
See `docs/program-logic.md`, §1.
-/

@[expose] public section

namespace Lantana

open Iris.ProgramLogic (toVal Language PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

/-- The thread pool: the expression of every thread, by id. -/
abbrev ThreadPool (Expr : Type) := List Expr

/-- A configuration: the thread pool and the state. -/
abbrev Cfg (Expr : Type) (State : Type) := ThreadPool Expr × State

section
variable {Expr State Event Val : Type} [Λ : Language Expr State Event Val]

/-- A step of thread `i` that emits the events `es`: its expression steps and the forked threads
are appended to the pool. -/
inductive ThreadStep (i : ThreadId) : Cfg Expr State → List Event → Cfg Expr State → Prop where
  | step {tp : ThreadPool Expr} {σ : State} {e₁ : Expr} {es : List Event} {e₂ : Expr}
      {σ₂ : State} {efs : List Expr} :
    tp[i]? = some e₁ → primStep (e₁, σ) es (e₂, σ₂, efs) →
    ThreadStep i (tp, σ) es (tp.set i e₂ ++ efs, σ₂)

/-- Thread `i` is a value: the configuration stutters. -/
def ThreadDone (i : ThreadId) (ρ₁ ρ₂ : Cfg Expr State) : Prop :=
  ∃ e, ρ₁.1[i]? = some e ∧ (toVal e).isSome ∧ ρ₂ = ρ₁

/-- Thread `i` is stuck: the configuration stutters. -/
def ThreadStuck (i : ThreadId) (ρ₁ ρ₂ : Cfg Expr State) : Prop :=
  ∃ e, ρ₁.1[i]? = some e ∧ PrimStep.Stuck (e, ρ₁.2) ∧ ρ₂ = ρ₁

/-- A trace step of thread `i` that emits the events `es`: its primitive step, or its stutter as
a value or when stuck, which emits none. -/
def TraceStep (i : ThreadId) (ρ₁ : Cfg Expr State) (es : List Event) (ρ₂ : Cfg Expr State) :
    Prop :=
  ThreadStep i ρ₁ es ρ₂ ∨ (es = [] ∧ (ThreadDone i ρ₁ ρ₂ ∨ ThreadStuck i ρ₁ ρ₂))

/-! ## Facts about trace steps -/

section Facts
variable {i j : ThreadId} {ρ₁ ρ₂ : Cfg Expr State} {es : List Event} {e : Expr}

/-- A step never shrinks the pool. -/
theorem ThreadStep.length_le (hs : ThreadStep i ρ₁ es ρ₂) : ρ₁.1.length ≤ ρ₂.1.length := by
  cases hs with
  | step _ _ => simp

/-- A trace step never shrinks the pool. -/
theorem TraceStep.length_le (hs : TraceStep j ρ₁ es ρ₂) : ρ₁.1.length ≤ ρ₂.1.length := by
  rcases hs with hs | ⟨-, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact hs.length_le
  · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- A step of thread `j` leaves the existing entry of another thread `i` in place. -/
theorem ThreadStep.get?_ne (hs : ThreadStep j ρ₁ es ρ₂) (hji : j ≠ i)
    (he : ρ₁.1[i]? = some e) : ρ₂.1[i]? = some e := by
  cases hs with
  | step _ _ =>
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp he
    dsimp only at he ⊢
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_set_ne hji, he]

/-- A trace step of thread `j` leaves the existing entry of another thread `i` in place. -/
theorem TraceStep.get?_ne (hs : TraceStep j ρ₁ es ρ₂) (hji : j ≠ i) (he : ρ₁.1[i]? = some e) :
    ρ₂.1[i]? = some e := by
  rcases hs with hs | ⟨-, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact hs.get?_ne hji he
  · exact he
  · exact he

/-- No trace step rewrites a value entry. -/
theorem TraceStep.get?_of_val (hs : TraceStep j ρ₁ es ρ₂) (he : ρ₁.1[i]? = some e)
    (hv : (toVal e).isSome) : ρ₂.1[i]? = some e := by
  by_cases hji : j = i
  · subst hji
    rcases hs with hs | ⟨-, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩
    · cases hs with
      | step hj hprim =>
        dsimp only at he
        rw [hj] at he
        cases he
        simp [Language.val_stuck hprim] at hv
    · exact he
    · exact he
  · exact hs.get?_ne hji he

/-- Entries are never removed by a trace step. -/
theorem TraceStep.isSome_of_isSome (hs : TraceStep j ρ₁ es ρ₂) (h : (ρ₁.1[i]?).isSome) :
    (ρ₂.1[i]?).isSome := by
  simp only [isSome_getElem?] at h ⊢
  exact Nat.lt_of_lt_of_le h hs.length_le

end Facts

section Run
variable {σ : Nat → Cfg Expr State} {i : ThreadId}

/-- Along a run of trace steps, an entry, once in the pool, stays in it. -/
theorem Cfg.isSome_mono (hrun : ∀ n, ∃ j es, TraceStep j (σ n) es (σ (n + 1))) {n k : Nat}
    (hnk : n ≤ k) : ((σ n).1[i]?).isSome → ((σ k).1[i]?).isSome := by
  intro h
  induction hnk with
  | refl => exact h
  | step _ ih =>
    obtain ⟨_, _, hs⟩ := hrun _
    exact hs.isSome_of_isSome ih

end Run

/-! ## Runs -/

/-- A position of a run: a configuration, and the events of the step that led to it. -/
abbrev EventCfg (Expr State Event : Type) := Cfg Expr State × List Event

/-- The configuration of a position. -/
abbrev EventCfg.cfg (c : EventCfg Expr State Event) : Cfg Expr State := c.1

/-- The events of the step into a position. -/
abbrev EventCfg.events (c : EventCfg Expr State Event) : List Event := c.2

/-- The events so far: those of the steps into positions `1` to `τ.pos`, in order. -/
def Trace.events (τ : Trace (EventCfg Expr State Event)) : List Event :=
  (List.range τ.pos).flatMap fun k => (τ.seq (k + 1)).events

/-- At position `0`, no event has been emitted. -/
@[simp] theorem Trace.events_of_pos_eq_zero {τ : Trace (EventCfg Expr State Event)}
    (h : τ.pos = 0) : τ.events = [] := by
  simp [Trace.events, h]

/-- The events so far at the next position: those so far and those of the step into it. -/
@[simp] theorem Trace.events_next (τ : Trace (EventCfg Expr State Event)) :
    τ.next.events = τ.events ++ (τ.seq (τ.pos + 1)).events := by
  simp [Trace.events, Trace.next, List.range_succ, List.flatMap_append]

/-! ## Stuck threads -/

/-- No thread of the pool of `ρ` is stuck: each is a value or can step. -/
def Cfg.NotStuck (ρ : Cfg Expr State) : Prop :=
  ∀ (i : ThreadId) (e : Expr), ρ.1[i]? = some e → PrimStep.NotStuck (e, ρ.2)

variable [Crash Expr State Event Val]

/-! ## Crashed threads -/

/-- Thread `i` is crashed at `ρ`: in the pool, and crashed in the state by the language. -/
def Cfg.Crashed (ρ : Cfg Expr State) (i : ThreadId) : Prop :=
  ∃ e, ρ.1[i]? = some e ∧ Crash.crashed e ρ.2

/-- A crashed thread is a thread of the pool. -/
theorem Cfg.Crashed.lt_length {ρ : Cfg Expr State} {i : ThreadId} (h : ρ.Crashed i) :
    i < ρ.1.length := by
  obtain ⟨e, he, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp he).1

/-- No thread beyond the pool is crashed. -/
theorem Cfg.not_crashed_of_le {ρ : Cfg Expr State} {i : ThreadId} (h : ρ.1.length ≤ i) :
    ¬ ρ.Crashed i :=
  fun hc => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hc.lt_length h)

/-- A crashed thread is not finished. -/
theorem Cfg.Crashed.not_val {ρ : Cfg Expr State} {i : ThreadId} {e : Expr} (h : ρ.Crashed i)
    (he : ρ.1[i]? = some e) : toVal e = none := by
  obtain ⟨e', he', hc⟩ := h
  rw [he] at he'
  cases he'
  exact Crash.crashed_not_val hc

/-- Configurations whose threads are crashed alike have equal `Crashed` predicates. -/
theorem Cfg.crashed_eq_of_iff {ρ₁ ρ₂ : Cfg Expr State} (h : ∀ j, ρ₂.Crashed j ↔ ρ₁.Crashed j) :
    Cfg.Crashed ρ₂ = Cfg.Crashed ρ₁ :=
  funext fun j => propext (h j)

/-- Thread `j` is crashed when its entry is. -/
theorem Cfg.crashed_iff_mem_getElem? {ρ : Cfg Expr State} {j : ThreadId} :
    Cfg.Crashed ρ j ↔ ∃ e ∈ ρ.1[j]?, Crash.crashed e ρ.2 :=
  .rfl

instance [∀ e σ, Decidable (Crash.crashed (Expr := Expr) (State := State) e σ)]
    (ρ : Cfg Expr State) (j : ThreadId) : Decidable (Cfg.Crashed ρ j) :=
  decidable_of_iff _ Cfg.crashed_iff_mem_getElem?.symm

/-- A step of thread `i` to an expression of the same status, with every status kept by the
state, keeps the statuses. -/
theorem Cfg.crashed_set_eq {tp : ThreadPool Expr} {i : ThreadId} {e₁ e₂ : Expr} {σ₁ σ₂ : State}
    (hi : tp[i]? = some e₁) (h₂ : Crash.crashed e₂ σ₂ ↔ Crash.crashed e₁ σ₁)
    (h : ∀ e : Expr, Crash.crashed e σ₂ ↔ Crash.crashed e σ₁) :
    Cfg.Crashed (tp.set i e₂, σ₂) = Cfg.Crashed (tp, σ₁) := by
  refine Cfg.crashed_eq_of_iff fun j => ?_
  by_cases hij : i = j
  · subst hij
    rw [show Cfg.Crashed (tp.set i e₂, σ₂) i ↔ Crash.crashed e₂ σ₂ from
      ⟨fun ⟨e, he, hc⟩ => by
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1] at he
          cases he
          exact hc,
        fun hc => ⟨e₂, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1, hc⟩⟩,
      h₂]
    exact ⟨fun hc => ⟨e₁, hi, hc⟩, fun ⟨e, he, hc⟩ => by rw [hi] at he; cases he; exact hc⟩
  · exact exists_congr fun e => by
      dsimp only
      rw [List.getElem?_set_ne hij]
      exact and_congr_right fun _ => h e

/-- In a language that never crashes, all configurations have the same crashed threads. -/
theorem Cfg.crashed_eq_of_never (hnc : ∀ (e : Expr) (σ : State), ¬ Crash.crashed e σ)
    (ρ₁ ρ₂ : Cfg Expr State) : Cfg.Crashed ρ₂ = Cfg.Crashed ρ₁ :=
  Cfg.crashed_eq_of_iff fun _ =>
    ⟨fun ⟨e, _, hc⟩ => (hnc e _ hc).elim, fun ⟨e, _, hc⟩ => (hnc e _ hc).elim⟩

/-- Thread `i`, if crashed at `ρ₁`, is still crashed at `ρ₂`. -/
def Cfg.StaysCrashed (i : ThreadId) (ρ₁ ρ₂ : Cfg Expr State) : Prop :=
  ρ₁.Crashed i → ρ₂.Crashed i

/-- A step that keeps the statuses keeps every crashed thread crashed. -/
theorem Cfg.staysCrashed_of_eq {ρ₁ ρ₂ : Cfg Expr State} (h : Cfg.Crashed ρ₂ = Cfg.Crashed ρ₁)
    (i : ThreadId) : Cfg.StaysCrashed i ρ₁ ρ₂ :=
  fun hc => h ▸ hc

/-- In a language that never crashes, crashing is permanent. -/
theorem Cfg.staysCrashed_of_never (hnc : ∀ (e : Expr) (σ : State), ¬ Crash.crashed e σ)
    (i : ThreadId) (ρ₁ ρ₂ : Cfg Expr State) : Cfg.StaysCrashed i ρ₁ ρ₂ :=
  Cfg.staysCrashed_of_eq (Cfg.crashed_eq_of_never hnc ρ₁ ρ₂) i

/-! ## Threads at a configuration -/

/-- Thread `i` is active at `ρ`: in the pool, not a value, and not crashed. -/
def Cfg.Active (i : ThreadId) (ρ : Cfg Expr State) : Prop :=
  ∃ e, ρ.1[i]? = some e ∧ toVal e = none ∧ ¬ Crash.crashed e ρ.2

/-- Thread `i` is not active at `ρ`: not in the pool, a value, or crashed. -/
def Cfg.Inactive (i : ThreadId) (ρ : Cfg Expr State) : Prop :=
  ρ.1[i]? = none ∨ (∃ e, ρ.1[i]? = some e ∧ (toVal e).isSome) ∨ ρ.Crashed i

theorem Cfg.active_or_inactive (i : ThreadId) (ρ : Cfg Expr State) :
    ρ.Active i ∨ ρ.Inactive i := by
  rcases h : ρ.1[i]? with _ | e
  · exact .inr (.inl h)
  · rcases hv : toVal e with _ | v
    · by_cases hc : Crash.crashed e ρ.2
      · exact .inr (.inr (.inr ⟨e, h, hc⟩))
      · exact .inl ⟨e, h, hv, hc⟩
    · exact .inr (.inr (.inl ⟨e, h, by simp [hv]⟩))

theorem Cfg.not_active_and_inactive (i : ThreadId) (ρ : Cfg Expr State) :
    ¬ (ρ.Active i ∧ ρ.Inactive i) := by
  rintro ⟨⟨e, he, hv, hc⟩, h | ⟨e', he', hv'⟩ | ⟨e', he', hc'⟩⟩
  · simp [he] at h
  · simp [he] at he'
    subst he'
    simp [hv] at hv'
  · simp [he] at he'
    subst he'
    exact hc hc'

/-- Inactivity is the negation of activity. -/
theorem Cfg.inactive_iff_not_active {i : ThreadId} {ρ : Cfg Expr State} :
    ρ.Inactive i ↔ ¬ ρ.Active i :=
  ⟨fun h ha => Cfg.not_active_and_inactive i ρ ⟨ha, h⟩,
    fun h => (Cfg.active_or_inactive i ρ).resolve_left h⟩

/-! ## Lantana's thread systems -/

/-- Runs as a thread system: thread `i` steps from one position to the next when its trace step
leads from the one configuration to the other and emits the events of the next position; its
activity is `Cfg.Active i` of the configuration. -/
instance : ThreadSystem (EventCfg Expr State Event) :=
  ⟨fun i c c' => TraceStep i c.cfg c'.events c'.cfg, fun i c => c.cfg.Active i⟩

/-- Configurations as a thread system: the step of thread `i` is `TraceStep i` with some events,
its activity `Cfg.Active i`. -/
instance : ThreadSystem (Cfg Expr State) := ⟨fun i ρ ρ' => ∃ es, TraceStep i ρ es ρ', Cfg.Active⟩

/-- The thread system's step on runs is the trace step that emits the events of the next
position. -/
@[simp] theorem EventCfg.step_def {i : ThreadId} {c c' : EventCfg Expr State Event} :
    ThreadSystem.step i c c' = TraceStep i c.cfg c'.events c'.cfg := rfl

/-- The thread system's activity on runs is `Cfg.Active` of the configuration. -/
@[simp] theorem EventCfg.active_def {i : ThreadId} {c : EventCfg Expr State Event} :
    ThreadSystem.active i c = c.cfg.Active i := rfl

/-- The thread system's step on configurations is the trace step with some events. -/
@[simp] theorem Cfg.step_def {i : ThreadId} {ρ₁ ρ₂ : Cfg Expr State} :
    ThreadSystem.step i ρ₁ ρ₂ = ∃ es : List Event, TraceStep i ρ₁ es ρ₂ := rfl

/-- The thread system's activity on configurations is `Cfg.Active`. -/
@[simp] theorem Cfg.active_def {i : ThreadId} {ρ : Cfg Expr State} :
    ThreadSystem.active i ρ = ρ.Active i := rfl

/-- A step of a run is a step of its configurations. -/
theorem EventCfg.step_cfg {i : ThreadId} {c c' : EventCfg Expr State Event}
    (h : ThreadSystem.step i c c') : ThreadSystem.step i c.cfg c'.cfg :=
  ⟨_, h⟩

/-- A position of a run and its configuration have the same active threads. -/
theorem EventCfg.active_cfg {i : ThreadId} {c : EventCfg Expr State Event} :
    ThreadSystem.active i c.cfg ↔ ThreadSystem.active i c :=
  Iff.rfl

/-- The configurations of a behavior form a behavior. -/
theorem EventCfg.isBehavior_map {τ : Trace (EventCfg Expr State Event)} (h : isBehavior τ) :
    isBehavior (τ.map EventCfg.cfg) :=
  fun m hm => let ⟨i, hs⟩ := h m hm; ⟨i, EventCfg.step_cfg hs⟩

/-! ## Activity across a trace step -/

section Activity
variable {i j : ThreadId} {ρ₁ ρ₂ : Cfg Expr State} {es : List Event}

/-- A trace step of another thread that keeps the statuses keeps thread `i` active. -/
theorem Cfg.active_of_step_ne (hs : TraceStep j ρ₁ es ρ₂) (hji : j ≠ i)
    (hkeep : Cfg.Crashed ρ₂ = Cfg.Crashed ρ₁) (h : ρ₁.Active i) : ρ₂.Active i := by
  obtain ⟨e, he, hv, hc⟩ := h
  have he₂ := hs.get?_ne hji he
  refine ⟨e, he₂, hv, fun hc₂ => ?_⟩
  obtain ⟨e', he', hc'⟩ : ρ₁.Crashed i := hkeep ▸ ⟨e, he₂, hc₂⟩
  rw [he] at he'
  cases he'
  exact hc hc'

/-- An inactive thread of the pool stays inactive across a trace step that keeps it crashed if it
is. -/
theorem Cfg.inactive_of_step_of_isSome (hs : TraceStep j ρ₁ es ρ₂)
    (hcr : Cfg.StaysCrashed i ρ₁ ρ₂) (hsome : (ρ₁.1[i]?).isSome) (h : ρ₁.Inactive i) :
    ρ₂.Inactive i := by
  rcases h with h | ⟨e, he, hv⟩ | hc
  · simp [h] at hsome
  · exact .inr (.inl ⟨e, hs.get?_of_val he hv, hv⟩)
  · exact .inr (.inr (hcr hc))

end Activity

/-! ## Threads along a run -/

section ActiveRun
variable {σ : Nat → Cfg Expr State} {i : ThreadId}

/-- Along a run where thread `i` stays crashed once crashed, the thread, in the pool and
inactive, stays inactive. -/
theorem Cfg.inactive_mono_of_isSome (hrun : ∀ n, ∃ j es, TraceStep j (σ n) es (σ (n + 1)))
    (hcr : ∀ n, Cfg.StaysCrashed i (σ n) (σ (n + 1))) {n k : Nat} (hnk : n ≤ k) :
    ((σ n).1[i]?).isSome → (σ n).Inactive i → (σ k).Inactive i := by
  intro hsome h
  induction hnk with
  | refl => exact h
  | step hle ih =>
    obtain ⟨_, _, hs⟩ := hrun _
    exact Cfg.inactive_of_step_of_isSome hs (hcr _) (Cfg.isSome_mono hrun hle hsome) ih

/-- **Convexity of activity**: along a run where thread `i` stays crashed once crashed, the
thread, active at two positions, is active at every position between them. -/
theorem Cfg.active_convex (hrun : ∀ n, ∃ j es, TraceStep j (σ n) es (σ (n + 1)))
    (hcr : ∀ n, Cfg.StaysCrashed i (σ n) (σ (n + 1))) :
    ∀ n m k, n ≤ m → m ≤ k → (σ n).Active i → (σ k).Active i → (σ m).Active i := by
  intro n m k hnm hmk hn hk
  obtain ⟨e₀, he₀, -⟩ := hn
  have hsome := Cfg.isSome_mono (i := i) hrun hnm (by simp [he₀])
  rcases he : (σ m).1[i]? with _ | e
  · simp [he] at hsome
  have hnot : ¬ (σ m).Inactive i := fun hm =>
    Cfg.not_active_and_inactive i (σ k) ⟨hk, Cfg.inactive_mono_of_isSome hrun hcr hmk hsome hm⟩
  refine ⟨e, he, ?_, fun hc => hnot (.inr (.inr ⟨e, he, hc⟩))⟩
  rcases hv : toVal e with _ | v
  · rfl
  · exact (hnot (.inr (.inl ⟨e, he, by simp [hv]⟩))).elim

end ActiveRun

/-! ## Fair scheduling of Lantana's threads -/

section Scheduling

open scoped TrProp

/-- Activity is convex along a behavior where thread `i`, once crashed, stays crashed. -/
theorem Cfg.convex_of_isBehavior {i : ThreadId} :
    (isBehavior ∧ₜ □ₜ TrProp.step (fun c c' : EventCfg Expr State Event =>
        Cfg.StaysCrashed i c.cfg c'.cfg)) ⊆
      Fairness.Action.convex (Fairness.Sched.action i) := by
  rintro τ ⟨hbeh, hcr⟩ m hm hA k hmk hev
  obtain ⟨k', hkk', hA'⟩ := TrProp.eventually_iff.mp hev
  have hle : ∀ n, τ.pos ≤ m + n := fun n => Nat.le_trans hm (Nat.le_add_right m n)
  have hrun : ∀ n, ∃ j es, TraceStep j (τ.seq (m + n)).cfg es (τ.seq (m + n + 1)).cfg :=
    fun n => let ⟨j, hs⟩ := isBehavior_iff.mp hbeh (m + n) (hle n); ⟨j, _, hs⟩
  have hcr' : ∀ n, Cfg.StaysCrashed i (τ.seq (m + n)).cfg (τ.seq (m + n + 1)).cfg :=
    fun n => hcr (m + n) (hle n)
  have h := Cfg.active_convex (σ := fun n => (τ.seq (m + n)).cfg) (i := i) hrun hcr' 0 (k - m)
    (k' - m) (Nat.zero_le _) (Nat.sub_le_sub_right hkk' m) (by simp only [Nat.add_zero]; exact hA)
    (by simp only [Nat.add_sub_cancel' (Nat.le_trans hmk hkk')]; exact hA')
  simp only [Nat.add_sub_cancel' hmk] at h
  exact h

/-- Fair scheduling of a thread is weak fairness along a behavior where the thread, once
crashed, stays crashed. -/
theorem Cfg.sched_strongFair_iff_weakFair {τ : Trace (EventCfg Expr State Event)}
    (hrun : isBehavior τ) (i : ThreadId)
    (hcr : (□ₜ TrProp.step fun c c' : EventCfg Expr State Event =>
      Cfg.StaysCrashed i c.cfg c'.cfg) τ) :
    Fairness.Sched.strongFair i τ ↔ Fairness.Action.weakFair (Fairness.Sched.action i) τ :=
  Fairness.Action.strongFair_iff_weakFair_of_convex (Cfg.convex_of_isBehavior τ ⟨hrun, hcr⟩)

end Scheduling

end

end Lantana
