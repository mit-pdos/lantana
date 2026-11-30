/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources

/-! # ToyMach: facts of the runs

Facts of the machine's behaviours that need no logic, stated with the trace operators so that
they compose with leads-to.

No step lowers the generation (`gen_le_of_primStep`, `gen_le_of_traceStep`).  A step from a
live era keeps it live, and then it emits nothing and appends to the queue (a hart's instruction
only appends, `exists_queue_eq_append_of_hartStep`), or pops the queue's head and emits it; or it
is the cut (`primStep_cases_of_live`, `traceStep_cases_of_live`).  So along a behaviour, from a
position where era `g` is live, the era stays live and what it has emitted and what it has sent
(the emitted bytes, then the queue) only grow, until a cut ends the generation
(`live_or_gen_lt_of_isBehavior`).  Hence:
a generation ends only by a cut (`eventually_powerOff_of_eventually_gen_lt`, and its form on
leads-to, `leadsTo_or_powerOff_of_leadsTo_or_gen_lt`); a queue that was not empty is empty
again in the same era only once more bytes are emitted
(`always_lt_length_openBytes_of_queue_ne_nil`); what was sent only grows while the era is live
(`always_le_length_openBytes_add_length_queue`).

Two rules of leads-to that `Lantana.Temporal.LeadsTo` lacks are proved here first: a goal
strengthened by a property that holds from every trigger on (`TrProp.leadsTo_and_always`), and
the plain forms of a family of leads-to with one exception, from one position on
(`TrProp.eventually_forall_leadsTo_of_forall_leadsTo_or`).
-/

@[expose] public section

/-! ## Rules of leads-to

General rules, for `Lantana.Temporal.LeadsTo`. -/

namespace Lantana.TrProp

variable {C : Type} {P Q R X : TrProp C}

open scoped Lantana.TrProp

/-- A goal strengthened by a property that holds from every trigger on. -/
theorem leadsTo_and_always : ((P ⇝ₜ Q) ∧ₜ □ₜ (P →ₜ □ₜ R)) ⊆ (P ⇝ₜ (Q ∧ₜ R)) := by
  intro τ ⟨h, hR⟩
  refine leadsTo_iff.mpr fun n hn hP => ?_
  obtain ⟨m, hnm, hQ⟩ := leadsTo_iff.mp h n hn hP
  exact ⟨m, hnm, hQ, hR n hn hP m hnm⟩

/-- Where the exception eventually stops, the plain forms of a family of leads-to with that
exception hold from one position on. -/
theorem eventually_forall_leadsTo_of_forall_leadsTo_or {α : Sort _} {P Q : α → TrProp C} :
    ((∀ₜ a, P a ⇝ₜ (Q a ∨ₜ X)) ∧ₜ (◇ₜ □ₜ ¬ₜ X)) ⊆ (◇ₜ (∀ₜ a, P a ⇝ₜ Q a)) := by
  intro τ ⟨h, hX⟩
  obtain ⟨n, hn, hX⟩ := eventually_iff.mp hX
  exact eventually_iff.mpr
    ⟨n, hn, fun a => leadsTo_of_leadsTo_or _ ⟨leadsTo_subset_always τ (h a) n hn, hX⟩⟩

end Lantana.TrProp

namespace Lantana.ToyMach

open Iris.ProgramLogic.PrimStep (primStep)
open scoped Lantana.TrProp

variable {g : Nat} {σ σ' : State} {e e' : Expr} {es : List Event} {efs : List Expr}
  {i : ThreadId} {ρ ρ' : Cfg Expr State}

/-! ## The steps of an era -/

/-- No step lowers the generation. -/
theorem gen_le_of_primStep (hs : primStep (e, σ) es (e', σ', efs)) : σ.gen ≤ σ'.gen := by
  cases e with
  | power =>
    obtain ⟨-, ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩ := hs
    · exact Nat.le_succ _
    · exact Nat.le_refl _
  | hart => exact Nat.le_of_eq (primStep_hart_inv hs).2.2.2.1.symm
  | dev => exact Nat.le_of_eq (primStep_dev_inv hs).2.2.1.symm

/-- No trace step lowers the generation. -/
theorem gen_le_of_traceStep (hs : TraceStep i ρ es ρ') : ρ.2.gen ≤ ρ'.2.gen := by
  rcases hs with hs | ⟨-, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · cases hs with
    | step _ hp => exact gen_le_of_primStep hp
  · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- A live hart's instruction appends to the queue. -/
theorem exists_queue_eq_append_of_hartStep {h : HartId} {m m' : Prog} {μ μ' : MState}
    (hs : HartStep h m μ m' μ') : ∃ bs, μ'.queue = μ.queue ++ bs := by
  cases hs with
  | send b => exact ⟨[b], rfl⟩
  | _ => exact ⟨[], (List.append_nil _).symm⟩

/-- A step from a state where era `g` is live: the era stays live, and the step emits nothing and
appends to the queue, or pops the queue's head and emits it; or the step is the cut, which emits
`powerOff`, turns the power off and ends generation `g`. -/
theorem primStep_cases_of_live (hs : primStep (e, σ) es (e', σ', efs)) (hl : σ.Live g) :
    (σ'.Live g ∧ ((es = [] ∧ ∃ bs, σ'.m.queue = σ.m.queue ++ bs) ∨
        ∃ b, es = [.byteOut b] ∧ σ.m.queue = b :: σ'.m.queue)) ∨
      (es = [.powerOff] ∧ σ'.pow = false ∧ σ'.gen = g + 1) := by
  have hnil : ∃ bs, σ.m.queue = σ.m.queue ++ bs := ⟨[], (List.append_nil _).symm⟩
  cases e with
  | power =>
    obtain ⟨-, rfl, -, rfl⟩ := (primStep_power_iff_of_pow_eq_true hl.1).mp hs
    exact .inr ⟨rfl, rfl, by rw [hl.2]⟩
  | hart gen h m =>
    by_cases hl' : σ.Live gen
    · obtain ⟨rfl, -, m', μ', hh, -, rfl⟩ := (primStep_hart_iff_of_live hl').mp hs
      exact .inl ⟨hl, .inl ⟨rfl, exists_queue_eq_append_of_hartStep hh⟩⟩
    · obtain ⟨rfl, -, -, rfl⟩ := (primStep_hart_iff_of_not_live hl').mp hs
      exact .inl ⟨hl, .inl ⟨rfl, hnil⟩⟩
  | dev gen d =>
    by_cases hl' : σ.Live gen
    · obtain ⟨-, d', μ', hd, -, rfl⟩ := (primStep_dev_iff_of_live hl').mp hs
      refine .inl ⟨hl, ?_⟩
      cases hd with
      | idle => exact .inl ⟨rfl, hnil⟩
      | choose => exact .inl ⟨rfl, hnil⟩
      | pop b q _ hq => exact .inr ⟨b, rfl, hq⟩
      | popEmpty => exact .inl ⟨rfl, hnil⟩
    · obtain ⟨rfl, -, -, rfl⟩ := (primStep_dev_iff_of_not_live hl').mp hs
      exact .inl ⟨hl, .inl ⟨rfl, hnil⟩⟩

/-- A trace step from a configuration where era `g` is live: the era stays live, and the step
emits nothing and appends to the queue, or pops the queue's head and emits it; or the step is
the cut, which emits `powerOff`, turns the power off and ends generation `g`. -/
theorem traceStep_cases_of_live (hs : TraceStep i ρ es ρ') (hl : ρ.2.Live g) :
    (ρ'.2.Live g ∧ ((es = [] ∧ ∃ bs, ρ'.2.m.queue = ρ.2.m.queue ++ bs) ∨
        ∃ b, es = [.byteOut b] ∧ ρ.2.m.queue = b :: ρ'.2.m.queue)) ∨
      (es = [.powerOff] ∧ ρ'.2.pow = false ∧ ρ'.2.gen = g + 1) := by
  have hnil : ∃ bs, ρ.2.m.queue = ρ.2.m.queue ++ bs := ⟨[], (List.append_nil _).symm⟩
  rcases hs with hs | ⟨rfl, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · cases hs with
    | step _ hp => exact primStep_cases_of_live hp hl
  · exact .inl ⟨hl, .inl ⟨rfl, hnil⟩⟩
  · exact .inl ⟨hl, .inl ⟨rfl, hnil⟩⟩

/-! ## Along a behaviour -/

variable {τ : Trace (EventCfg Expr State Event)}

/-- Along a behaviour, from a position where era `g` is live: at every later position, the era
is still live, and the bytes it has emitted and the bytes it has sent (the emitted bytes, then
the queue) have only grown; or generation `g` is over, and the power was off at some position
in between. -/
theorem live_or_gen_lt_of_isBehavior (hbeh : isBehavior τ) (hl : τ.now.cfg.2.Live g) {k : Nat}
    (hk : τ.pos ≤ k) :
    ((τ.seq k).cfg.2.Live g ∧
        openBytes τ.events <+: openBytes ({ τ with pos := k } : Trace _).events ∧
        openBytes τ.events ++ τ.now.cfg.2.m.queue <+:
          openBytes ({ τ with pos := k } : Trace _).events ++ (τ.seq k).cfg.2.m.queue) ∨
      (g < (τ.seq k).cfg.2.gen ∧ ∃ j, τ.pos ≤ j ∧ j ≤ k ∧ (τ.seq j).cfg.2.pow = false) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact .inl ⟨hl, List.prefix_refl _, List.prefix_refl _⟩
  | succ d ih =>
    obtain ⟨i, hs⟩ := isBehavior_iff.mp hbeh (τ.pos + d) (Nat.le_add_right _ _)
    have hev : ({ τ with pos := τ.pos + d + 1 } : Trace _).events =
        ({ τ with pos := τ.pos + d } : Trace _).events ++ (τ.seq (τ.pos + d + 1)).events :=
      Trace.events_next { τ with pos := τ.pos + d }
    rw [← Nat.add_assoc, hev]
    rcases ih (Nat.le_add_right _ _) with ⟨hlk, h₁, h₂⟩ | ⟨hg, j, hj, hjk, hp⟩
    · rcases traceStep_cases_of_live hs hlk with ⟨hl', ⟨hes, bs, hq⟩ | ⟨b, hes, hq⟩⟩ | ⟨-, hp, hg⟩
      · rw [hes, List.append_nil, hq, ← List.append_assoc]
        exact .inl ⟨hl', h₁, h₂.trans (List.prefix_append _ _)⟩
      · rw [hes, openBytes_append_byteOut, List.append_assoc, List.singleton_append, ← hq]
        exact .inl ⟨hl', h₁.trans (List.prefix_append _ _), h₂⟩
      · exact .inr ⟨by omega, τ.pos + d + 1, by omega, Nat.le_refl _, hp⟩
    · exact .inr ⟨Nat.lt_of_lt_of_le hg (gen_le_of_traceStep hs), j, hj, Nat.le_succ_of_le hjk, hp⟩

/-! ## The facts on traces -/

/-- **A generation ends only by a cut.**  On a behaviour, where era `g` is live and generation
`g` is eventually over, the power is eventually off. -/
theorem eventually_powerOff_of_eventually_gen_lt (hbeh : isBehavior τ) (g : Nat) :
    ((TrProp.state fun σ _ => σ.Live g) ∧ₜ ◇ₜ TrProp.state fun σ _ => g < σ.gen) τ →
      (◇ₜ TrProp.state fun σ _ => σ.pow = false) τ := by
  rintro ⟨hl, hev⟩
  obtain ⟨k, hk, hg⟩ := TrProp.eventually_iff.mp hev
  rcases live_or_gen_lt_of_isBehavior hbeh hl hk with ⟨hl', -⟩ | ⟨-, j, hj, -, hp⟩
  · exact absurd hl'.2 (Nat.ne_of_gt hg)
  · exact TrProp.eventually_iff.mpr ⟨j, hj, hp⟩

/-- A generation ends only by a cut, on leads-to: on a behaviour, where the trigger says that era
`g` is live, the exception "generation `g` is over" becomes "the power is off". -/
theorem leadsTo_or_powerOff_of_leadsTo_or_gen_lt (hbeh : isBehavior τ) {g : Nat}
    {P Q : TrProp (EventCfg Expr State Event)} (hP : P ⊆ TrProp.state fun σ _ => σ.Live g) :
    (P ⇝ₜ (Q ∨ₜ TrProp.state fun σ _ => g < σ.gen)) τ →
      (P ⇝ₜ (Q ∨ₜ TrProp.state fun σ _ => σ.pow = false)) τ := by
  intro h
  refine TrProp.leadsTo_iff.mpr fun n hn hPn => ?_
  obtain ⟨m, hnm, hQ | hg⟩ := TrProp.leadsTo_iff.mp h n hn hPn
  · exact ⟨m, hnm, .inl hQ⟩
  · obtain ⟨k, hk, hp⟩ := TrProp.eventually_iff.mp
      (eventually_powerOff_of_eventually_gen_lt (hbeh.always n hn) g
        ⟨hP _ hPn, TrProp.eventually_iff.mpr ⟨m, hnm, hg⟩⟩)
    exact ⟨k, hk, .inr hp⟩

/-- **The queue shrinks only by a pop that emits.**  On a behaviour, where era `g` is live with
`e` bytes emitted and a non-empty queue, wherever later the era is live with an empty queue,
it has emitted more than `e` bytes. -/
theorem always_lt_length_openBytes_of_queue_ne_nil (hbeh : isBehavior τ) (g e : Nat) :
    (TrProp.stateEvents fun σ es _ => σ.Live g ∧ (openBytes es).length = e ∧ σ.m.queue ≠ []) τ →
      (□ₜ TrProp.stateEvents fun σ es _ =>
        σ.Live g → σ.m.queue = [] → e < (openBytes es).length) τ := by
  rintro ⟨hl, rfl, hq⟩ k hk hlk hqk
  rcases live_or_gen_lt_of_isBehavior hbeh hl hk with ⟨-, -, h⟩ | ⟨hg, -⟩
  · change (τ.seq k).cfg.2.m.queue = [] at hqk
    have hlen := h.length_le
    have hq' := List.length_pos_iff.mpr hq
    rw [hqk] at hlen
    simp only [List.length_append, List.length_nil] at hlen
    omega
  · exact absurd hlk.2 (Nat.ne_of_gt hg)

/-- **What was sent only grows while the era is live.**  On a behaviour, where era `g` is live
with at least `n` bytes sent (emitted or queued), wherever later the era is live, it has sent at
least `n` bytes. -/
theorem always_le_length_openBytes_add_length_queue (hbeh : isBehavior τ) (g n : Nat) :
    (TrProp.stateEvents fun σ es _ => σ.Live g ∧ n ≤ (openBytes es).length + σ.m.queue.length)
        τ →
      (□ₜ TrProp.stateEvents fun σ es _ =>
        σ.Live g → n ≤ (openBytes es).length + σ.m.queue.length) τ := by
  rintro ⟨hl, hn⟩ k hk hlk
  rcases live_or_gen_lt_of_isBehavior hbeh hl hk with ⟨-, -, h⟩ | ⟨hg, -⟩
  · have hlen := h.length_le
    simp only [List.length_append] at hlen
    exact Nat.le_trans hn hlen
  · exact absurd hlk.2 (Nat.ne_of_gt hg)

end Lantana.ToyMach
