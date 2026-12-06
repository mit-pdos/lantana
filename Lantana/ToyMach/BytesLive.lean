/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Runs
public import Lantana.ToyMach.SpecBytes

/-! # ToyMach: item 5 on traces

Item 5 (`bytesLive`) on a behavior, from the trace reading of the device's promises
(`devPopsLive`): whenever era `g` is live with `e` bytes emitted and a non-empty queue,
eventually it is live and has emitted more than `e` bytes or its queue is empty, or generation
`g` is over.  With the facts of the runs (`Lantana.ToyMach.Runs`), one promise gives one more
byte emitted, or the power off (`leadsTo_pop_of_devPopsLive`).  While byte `n` is not emitted
the queue is not empty, so induction on the bytes still to emit
(`leadsTo_emitted_of_devPopsLive`) gives item 5 (`bytesLive_of_devPopsLive`).  Where the power
eventually stays on, item 5 holds in the plain form from some position on
(`eventually_forall_leadsTo_of_bytesLive`).
See `docs/toymach.md`, §10. -/

@[expose] public section

namespace Lantana.ToyMach

open scoped Lantana.TrProp

/-- The trace reading of the device's promises: whenever era `g` is live with `e` bytes emitted
and a non-empty queue, eventually it is live and has emitted more than `e` bytes or its queue is
empty, or generation `g` is over; for every `g` and `e`. -/
def devPopsLive : TrProp (EventCfg Expr State Event) := fun τ =>
  ∀ g e, ((TrProp.stateEvents fun σ es _ =>
      σ.Live g ∧ (openBytes es).length = e ∧ σ.m.queue ≠ [])
    ⇝ₜ ((TrProp.stateEvents fun σ es _ =>
        σ.Live g ∧ (e < (openBytes es).length ∨ σ.m.queue = [])) ∨ₜ
      TrProp.state fun σ _ => g < σ.gen)) τ

variable {τ : Trace (EventCfg Expr State Event)}

/-- **One more byte.**  On a behavior, with the device's promises: where era `g` is live with
`e ≤ n` bytes emitted and more than `n` bytes sent, eventually it is live and has emitted more
than `e` bytes and sent more than `n`, or the power is off. -/
theorem leadsTo_pop_of_devPopsLive (hbeh : isBehavior τ) (h : devPopsLive τ) {g n e : Nat}
    (hen : e ≤ n) :
    ((TrProp.stateEvents fun σ es _ =>
        σ.Live g ∧ (openBytes es).length = e ∧ n < (openBytes es).length + σ.m.queue.length)
      ⇝ₜ ((TrProp.stateEvents fun σ es _ =>
          σ.Live g ∧ e < (openBytes es).length ∧
            n < (openBytes es).length + σ.m.queue.length) ∨ₜ
        TrProp.state fun σ _ => σ.pow = false)) τ := by
  have h₁ := TrProp.leadsTo_mono (P' := TrProp.stateEvents fun σ es _ =>
      σ.Live g ∧ (openBytes es).length = e ∧ n < (openBytes es).length + σ.m.queue.length)
    (fun _ ⟨hl, he, hs⟩ => ⟨hl, he, List.ne_nil_of_length_pos (by omega)⟩)
    (TrProp.subset_refl _) τ
    (leadsTo_or_powerOff_of_leadsTo_or_gen_lt hbeh (fun _ hP => hP.1) (h g e))
  have h₂ : (□ₜ ((TrProp.stateEvents fun σ es _ =>
        σ.Live g ∧ (openBytes es).length = e ∧ n < (openBytes es).length + σ.m.queue.length) →ₜ
      □ₜ TrProp.stateEvents fun σ es _ => σ.Live g →
        (σ.m.queue = [] → e < (openBytes es).length) ∧
          n < (openBytes es).length + σ.m.queue.length)) τ := by
    intro k hk ⟨hl, he, hs⟩ m hm hlm
    exact ⟨always_lt_length_openBytes_of_queue_ne_nil (hbeh.always k hk) g e
        ⟨hl, he, List.ne_nil_of_length_pos (by omega)⟩ m hm hlm,
      always_le_length_openBytes_add_length_queue (hbeh.always k hk) g (n + 1) ⟨hl, hs⟩ m hm hlm⟩
  refine TrProp.leadsTo_mono (TrProp.subset_refl _) ?_ τ (TrProp.leadsTo_and_always τ ⟨h₁, h₂⟩)
  rintro _ ⟨⟨hl, he | hq⟩ | hp, hR⟩
  · exact .inl ⟨hl, he, (hR hl).2⟩
  · exact .inl ⟨hl, (hR hl).1 hq, (hR hl).2⟩
  · exact .inr hp

/-- **The bytes still to emit.**  On a behavior, with the device's promises: where era `g` is
live with at least `e` bytes emitted and more than `n` sent, and `n < e + k`, eventually it is
live and has emitted more than `n` bytes, or the power is off. -/
theorem leadsTo_emitted_of_devPopsLive (hbeh : isBehavior τ) (h : devPopsLive τ) {g n : Nat}
    (k e : Nat) (hk : n < e + k) :
    ((TrProp.stateEvents fun σ es _ =>
        σ.Live g ∧ e ≤ (openBytes es).length ∧ n < (openBytes es).length + σ.m.queue.length)
      ⇝ₜ ((TrProp.stateEvents fun σ es _ => σ.Live g ∧ n < (openBytes es).length) ∨ₜ
        TrProp.state fun σ _ => σ.pow = false)) τ := by
  induction k generalizing e with
  | zero =>
    exact TrProp.leadsTo_iff.mpr fun m _ ⟨hl, he, _⟩ => ⟨m, Nat.le_refl _, .inl ⟨hl, by omega⟩⟩
  | succ k ih =>
    by_cases hne : n < e
    · exact TrProp.leadsTo_iff.mpr fun m _ ⟨hl, he, _⟩ =>
        ⟨m, Nat.le_refl _, .inl ⟨hl, by omega⟩⟩
    have ih' := ih (e + 1) (by omega)
    refine TrProp.leadsTo_mono ?_ (TrProp.subset_refl _) τ (TrProp.or_leadsTo τ
      ⟨ih', TrProp.leadsTo_or_trans τ ⟨leadsTo_pop_of_devPopsLive hbeh h (by omega), ih'⟩⟩)
    rintro _ ⟨hl, he, hs⟩
    rcases Nat.lt_or_eq_of_le he with he | he
    · exact .inl ⟨hl, he, hs⟩
    · exact .inr ⟨hl, he.symm, hs⟩

/-- **Item 5 on traces.**  On a behavior, the device's promises give that every byte sent is
eventually emitted or the power is off. -/
theorem bytesLive_of_devPopsLive (hbeh : isBehavior τ) (h : devPopsLive τ) : bytesLive τ :=
  fun g n => TrProp.leadsTo_mono (fun _ ⟨hl, hs⟩ => ⟨hl, Nat.zero_le _, hs⟩)
    (TrProp.subset_refl _) τ (leadsTo_emitted_of_devPopsLive hbeh h (n + 1) 0 (by omega))

/-- **Item 5 in the plain form.**  Where the power eventually stays on, from some position on:
whenever era `g` is live and has sent more than `n` bytes, eventually it has emitted more than
`n` bytes; for every `g` and `n`. -/
theorem eventually_forall_leadsTo_of_bytesLive (h : bytesLive τ)
    (hon : (◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => σ.pow = false) τ) :
    (◇ₜ (∀ₜ g n, (TrProp.stateEvents fun σ es _ =>
        σ.Live g ∧ n < (openBytes es).length + σ.m.queue.length)
      ⇝ₜ TrProp.stateEvents fun σ es _ => σ.Live g ∧ n < (openBytes es).length)) τ := by
  obtain ⟨m, hm, h'⟩ := TrProp.eventually_iff.mp
    (TrProp.eventually_forall_leadsTo_of_forall_leadsTo_or τ
      ⟨fun p : Nat × Nat => h p.1 p.2, hon⟩)
  exact TrProp.eventually_iff.mpr ⟨m, hm, fun g n => h' (g, n)⟩

end Lantana.ToyMach
