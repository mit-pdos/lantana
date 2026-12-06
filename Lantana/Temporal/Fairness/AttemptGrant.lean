/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Temporal.Fairness.MissHit

/-! # The core: attempt–grant fairness over trace properties

`AttemptGrant` is the core of the fairness theory, over two trace properties, the attempts and the
grants: `hit`, `miss`, `fair` (infinitely many misses force infinitely many hits), `isCounter`
and `certain`.  Its theorems are stated once for every instance: the meaning (`fair_iff_attempt`),
the counter (`fair_iff_counter`) and its rules (`counter_reset`, `counter_drop`, `counter_stay`),
what it bounds (`counter_bounds_misses`), restriction (`fair_mono`) and a certain grant
(`fair_of_certain`).  They are proved from the engine `MissHit`.
See `docs/temporal.md`, §3.2.
-/

@[expose] public section

namespace Lantana.Fairness

open scoped Lantana.TrProp

namespace AttemptGrant

variable {C : Type}

/-! ### Definitions -/

/-- A granted attempt. -/
def hit (attempt grant : TrProp C) : TrProp C := attempt ∧ₜ grant

/-- A refused attempt. -/
def miss (attempt grant : TrProp C) : TrProp C := attempt ∧ₜ ¬ₜ grant

/-- Attempt–grant fairness: infinitely many refused attempts force infinitely many granted
ones. -/
def fair (attempt grant : TrProp C) : TrProp C :=
  □ₜ ◇ₜ miss attempt grant →ₜ □ₜ ◇ₜ hit attempt grant

/-- The counter: zero at a granted attempt, one more at a refused attempt than at the next
position, unchanged where there is no attempt; from the current position on. -/
def isCounter (attempt grant : TrProp C) (δ : Nat → Nat) : TrProp C :=
  □ₜ ((hit attempt grant →ₜ TrProp.atPos fun n => δ n = 0) ∧ₜ
    (miss attempt grant →ₜ TrProp.atPos fun n => δ n = δ (n + 1) + 1) ∧ₜ
    (¬ₜ attempt →ₜ TrProp.atPos fun n => δ n = δ (n + 1)))

/-- Every attempt is granted, from the current position on. -/
def certain (attempt grant : TrProp C) : TrProp C := □ₜ (attempt →ₜ grant)

variable {attempt grant : TrProp C} {δ : Nat → Nat} {τ : Trace C}

/-! ### Hits, misses and the meaning of fairness -/

/-- No position is both a granted and a refused attempt. -/
theorem hit_miss_exclusive : ¬ (hit attempt grant τ ∧ miss attempt grant τ) :=
  fun ⟨hh, hm⟩ => hm.2 hh.2

/-- The attempts are exactly the granted and the refused attempts. -/
theorem attempt_iff : attempt τ ↔ hit attempt grant τ ∨ miss attempt grant τ :=
  ⟨fun ha => (Classical.em (grant τ)).imp (And.intro ha) (And.intro ha),
    fun h => h.elim And.left And.left⟩

/-- Fairness is the same at every position of the run. -/
theorem fair_absolute : TrProp.Absolute (fair attempt grant) :=
  TrProp.absolute_imp TrProp.absolute_always_eventually TrProp.absolute_always_eventually

/-- The meaning: infinitely many attempts force infinitely many granted ones. -/
theorem fair_iff_attempt :
    fair attempt grant τ ↔ ((□ₜ ◇ₜ attempt) τ → (□ₜ ◇ₜ hit attempt grant) τ) := by
  change ((□ₜ ◇ₜ miss attempt grant) τ → _) ↔ _
  simp only [always_eventually_iff_infOften]
  constructor
  · intro hag hinf
    apply Classical.byContradiction
    intro hno
    obtain ⟨N, hN⟩ := MissHit.eventually_not_of_not_infOften hno
    apply hno
    apply hag
    intro n
    obtain ⟨m, hm, ham⟩ := hinf (n + N)
    have hhm : ¬ TrProp.Along (hit attempt grant) τ m :=
      hN m (Nat.le_trans (Nat.le_add_left N n) hm)
    exact ⟨m, Nat.le_trans (Nat.le_add_right n N) hm, (attempt_iff.1 ham).resolve_left hhm⟩
  · intro h hinf
    exact h (MissHit.infOften_mono (fun _ hm => hm.1) hinf)

/-! ### The counter and its rules

At a granted attempt the counter resets, at a refused attempt it drops by one, and where there is
no attempt it stays (`isCounter_iff`).  The rules are stated at the current position. -/

/-- Attempt–grant fairness is the existence of a counter. -/
theorem fair_iff_counter : fair attempt grant τ ↔ ∃ δ, isCounter attempt grant δ τ := by
  constructor
  · intro hag
    have hmh : MissHit.Fair (TrProp.Along (hit attempt grant) τ)
        (TrProp.Along (miss attempt grant) τ) := fun hinf =>
      always_eventually_iff_infOften.1 (hag (always_eventually_iff_infOften.2 hinf))
    obtain ⟨hreset, hdrop, hstay⟩ := MissHit.counter_spec (fun _ => hit_miss_exclusive) hmh
    exact ⟨MissHit.budget _ _, fun m _ =>
      ⟨hreset m, hdrop m, fun ha => hstay m (fun h => ha h.1) fun h => ha h.1⟩⟩
  · rintro ⟨δ, hδ⟩ hmiss
    have hδ' : MissHit.IsCounter (fun n => TrProp.Along (hit attempt grant) τ (τ.pos + n))
        (fun n => TrProp.Along (miss attempt grant) τ (τ.pos + n)) fun n => δ (τ.pos + n) :=
      ⟨fun _ => (hδ _ (Nat.le_add_right _ _)).1, fun _ => (hδ _ (Nat.le_add_right _ _)).2.1,
        fun _ hh hm => (hδ _ (Nat.le_add_right _ _)).2.2 fun ha =>
          (attempt_iff.1 ha).elim hh hm⟩
    have hinf := (MissHit.infOften_shift (k := τ.pos)).2 (always_eventually_iff_infOften.1 hmiss)
    exact always_eventually_iff_infOften.2
      (MissHit.infOften_shift.1 (MissHit.fair_of_counter hδ' hinf))

/-- Attempt–grant fairness gives a counter. -/
theorem counter_of_fair (hag : fair attempt grant τ) : ∃ δ, isCounter attempt grant δ τ :=
  fair_iff_counter.1 hag

/-- A counter gives attempt–grant fairness. -/
theorem fair_of_counter (hδ : isCounter attempt grant δ τ) : fair attempt grant τ :=
  fair_iff_counter.2 ⟨δ, hδ⟩

/-- A counter from `τ` is a counter from every later position. -/
theorem isCounter.mono (hδ : isCounter attempt grant δ τ) {m : Nat} (hm : τ.pos ≤ m) :
    isCounter attempt grant δ { τ with pos := m } :=
  TrProp.always_idem τ hδ m hm

/-- Reset: the counter is zero at a granted attempt. -/
theorem counter_reset (hδ : isCounter attempt grant δ τ) (ha : attempt τ) (hg : grant τ) :
    δ τ.pos = 0 :=
  (TrProp.always_elim τ hδ).1 ⟨ha, hg⟩

/-- Drop: at a refused attempt the counter is one more than at the next position. -/
theorem counter_drop (hδ : isCounter attempt grant δ τ) (ha : attempt τ) (hg : ¬ grant τ) :
    δ τ.pos = δ (τ.pos + 1) + 1 :=
  (TrProp.always_elim τ hδ).2.1 ⟨ha, hg⟩

/-- Stay: where there is no attempt the counter is unchanged. -/
theorem counter_stay (hδ : isCounter attempt grant δ τ) (ha : ¬ attempt τ) :
    δ τ.pos = δ (τ.pos + 1) :=
  (TrProp.always_elim τ hδ).2.2 ha

/-- The counter, by its three rules at every position from the current one on. -/
theorem isCounter_iff : isCounter attempt grant δ τ ↔
    ∀ m, τ.pos ≤ m →
      (TrProp.Along attempt τ m → TrProp.Along grant τ m → δ m = 0) ∧
      (TrProp.Along attempt τ m → ¬ TrProp.Along grant τ m → δ m = δ (m + 1) + 1) ∧
      (¬ TrProp.Along attempt τ m → δ m = δ (m + 1)) :=
  ⟨fun hδ m hm => ⟨fun ha hg => (hδ m hm).1 ⟨ha, hg⟩, fun ha hg => (hδ m hm).2.1 ⟨ha, hg⟩,
      (hδ m hm).2.2⟩,
    fun h m hm => ⟨fun hh => (h m hm).1 hh.1 hh.2, fun hmiss => (h m hm).2.1 hmiss.1 hmiss.2,
      (h m hm).2.2⟩⟩

/-! ### What a counter bounds -/

/-- A refused attempt has a positive counter. -/
theorem counter_pos_of_miss (hδ : isCounter attempt grant δ τ) (h : miss attempt grant τ) :
    0 < δ τ.pos := by
  have := counter_drop hδ h.1 h.2
  omega

/-- The base case of a waiter's induction: an attempt made at counter zero is granted. -/
theorem grant_of_attempt_of_counter_zero (hδ : isCounter attempt grant δ τ) (ha : attempt τ)
    (h0 : δ τ.pos = 0) : grant τ :=
  Classical.byContradiction fun hg => Nat.ne_of_gt (counter_pos_of_miss hδ ⟨ha, hg⟩) h0

/-- The bound: with no granted attempt in the next `k` positions, the refused attempts in that
window plus the counter at its end are at most the counter now. -/
theorem counter_bounds_misses (hδ : isCounter attempt grant δ τ) (k : Nat)
    (hno : ∀ m, τ.pos ≤ m → m < τ.pos + k → ¬ TrProp.Along (hit attempt grant) τ m) :
    δ (τ.pos + k) + MissHit.countMiss (TrProp.Along (miss attempt grant) τ) τ.pos k ≤ δ τ.pos := by
  have hδ' := isCounter_iff.1 hδ
  suffices h : ∀ k n, τ.pos ≤ n →
      (∀ m, n ≤ m → m < n + k → ¬ TrProp.Along (hit attempt grant) τ m) →
      δ (n + k) + MissHit.countMiss (TrProp.Along (miss attempt grant) τ) n k ≤ δ n from
    h k τ.pos (Nat.le_refl _) hno
  intro k
  induction k with
  | zero =>
    intro n _ _
    simp
  | succ k ih =>
    intro n hn hno
    have ih' := ih (n + 1) (Nat.le_succ_of_le hn) fun m hm1 hm2 => hno m (by omega) (by omega)
    have e : n + (k + 1) = n + 1 + k := by omega
    rw [e]
    rcases Classical.em (TrProp.Along attempt τ n) with ha | ha
    · have hg : ¬ TrProp.Along grant τ n := fun hg => hno n (Nat.le_refl n) (by omega) ⟨ha, hg⟩
      rw [MissHit.countMiss_succ_of_miss (miss := TrProp.Along (miss attempt grant) τ) ⟨ha, hg⟩]
      have := (hδ' n hn).2.1 ha hg
      omega
    · rw [MissHit.countMiss_succ_of_not_miss (miss := TrProp.Along (miss attempt grant) τ)
        fun hm => ha hm.1]
      have := (hδ' n hn).2.2 ha
      omega

/-! ### Restriction -/

/-- Fairness survives shrinking the attempts to a subset that still contains every granted
attempt, the two inclusions holding from the current position on. -/
theorem fair_mono {attempt' : TrProp C} :
    (□ₜ (attempt' →ₜ attempt) ∧ₜ □ₜ (attempt ∧ₜ grant →ₜ attempt') ∧ₜ fair attempt grant) ⊆
      fair attempt' grant := by
  rintro τ ⟨hatt, hgr, hag⟩ hmiss
  have hmiss' : (□ₜ ◇ₜ miss attempt grant) τ := TrProp.always_eventually_iff.mpr fun n hn => by
    obtain ⟨m, hnm, ha, hg⟩ := TrProp.always_eventually_iff.mp hmiss n hn
    exact ⟨m, hnm, hatt m (Nat.le_trans hn hnm) ha, hg⟩
  refine TrProp.always_eventually_iff.mpr fun n hn => ?_
  obtain ⟨m, hnm, hh⟩ := TrProp.always_eventually_iff.mp (hag hmiss') n hn
  exact ⟨m, hnm, hgr m (Nat.le_trans hn hnm) hh, hh.2⟩

/-- Restriction with the inclusions as entailments. -/
theorem fair_mono_of_subset {attempt' : TrProp C} (hatt : attempt' ⊆ attempt)
    (hgr : (attempt ∧ₜ grant) ⊆ attempt') : fair attempt grant ⊆ fair attempt' grant :=
  fun τ hag => fair_mono τ ⟨fun _ _ => hatt _, fun _ _ => hgr _, hag⟩

/-! ### A certain grant -/

/-- A certain grant gives fairness outright. -/
theorem fair_of_certain : certain attempt grant ⊆ fair attempt grant := by
  intro τ hc hmiss
  obtain ⟨m, hm, ha, hg⟩ := TrProp.always_eventually_iff.mp hmiss τ.pos (Nat.le_refl _)
  exact absurd (hc m hm ha) hg

/-- With a certain grant the zero function is a counter. -/
theorem counter_zero_of_certain (hc : certain attempt grant τ) :
    isCounter attempt grant (fun _ => 0) τ :=
  fun m hm => ⟨fun _ => rfl, fun hmiss => absurd (hc m hm hmiss.1) hmiss.2, fun _ => rfl⟩

end AttemptGrant

end Lantana.Fairness
