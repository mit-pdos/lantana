/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Temporal.TracePropRules

/-! # Leads-to

`P ⇝ₜ Q` (leads to) is `□ₜ (P →ₜ ◇ₜ Q)`: from the current position on, wherever the trigger `P`
holds, the goal `Q` holds then or later.  This module has its reading at positions, its rules of
entailment, and the form with an exception: `P ⇝ₜ (Q ∨ₜ X)`, the goal or the exception `X`, which
is leads-to at a disjunction and has no definition of its own.  Where the exception eventually
stops (`◇ₜ □ₜ ¬ₜ X`), the plain form holds from some position on
(`eventually_leadsTo_of_leadsTo_or`).
See `docs/temporal.md`, §1.
-/

@[expose] public section

namespace Lantana.TrProp

variable {C : Type}
variable {P Q R X P' Q' X' : TrProp C}

open scoped Lantana.TrProp

/-- `P ⇝ₜ Q` (leads to): at every position from the current one on, `P` implies that `Q` holds
then or later. -/
def leadsTo (P Q : TrProp C) : TrProp C := □ₜ (P →ₜ ◇ₜ Q)

@[inherit_doc] scoped infixr:25 " ⇝ₜ " => TrProp.leadsTo

/-- `P ⇝ₜ Q` at positions: wherever `P` holds from the current position on, `Q` holds at that
position or a later one. -/
theorem leadsTo_iff {τ : Trace C} :
    (P ⇝ₜ Q) τ ↔
      ∀ n, τ.pos ≤ n → P { τ with pos := n } → ∃ m, n ≤ m ∧ Q { τ with pos := m } :=
  forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ => eventually_iff

/-! ## Rules -/

/-- Leads-to at the current position. -/
theorem leadsTo_elim : ((P ⇝ₜ Q) ∧ₜ P) ⊆ (◇ₜ Q) := fun τ ⟨h, hP⟩ => always_elim τ h hP

theorem leadsTo_refl (P : TrProp C) : R ⊆ (P ⇝ₜ P) := fun _ _ _ _ hP => eventually_intro _ hP

/-- Leads-to holds at every later position. -/
theorem leadsTo_subset_always : (P ⇝ₜ Q) ⊆ (□ₜ (P ⇝ₜ Q)) := always_idem

theorem leadsTo_mono (h₁ : P' ⊆ P) (h₂ : Q ⊆ Q') : (P ⇝ₜ Q) ⊆ (P' ⇝ₜ Q') :=
  always_mono (imp_mono h₁ (eventually_mono h₂))

theorem leadsTo_of_always_imp : (□ₜ (P →ₜ Q)) ⊆ (P ⇝ₜ Q) :=
  always_mono (imp_mono (subset_refl _) eventually_intro)

/-- Leads-to from an always whose formula, with the trigger, gives the goal then or later. -/
theorem leadsTo_of_always (h : (R ∧ₜ P) ⊆ (◇ₜ Q)) : (□ₜ R) ⊆ (P ⇝ₜ Q) :=
  always_mono fun τ hR hP => h τ ⟨hR, hP⟩

/-- With `◇ₜ P`, `P ⇝ₜ Q` gives `◇ₜ Q`. -/
theorem leadsTo_eventually : ((P ⇝ₜ Q) ∧ₜ (◇ₜ P)) ⊆ (◇ₜ Q) := by
  intro τ ⟨h, hP⟩
  obtain ⟨m, hm, hP⟩ := eventually_iff.mp hP
  obtain ⟨k, hk, hQ⟩ := leadsTo_iff.mp h m hm hP
  exact eventually_iff.mpr ⟨k, Nat.le_trans hm hk, hQ⟩

/-- With `□ₜ ◇ₜ P`, `P ⇝ₜ Q` gives `□ₜ ◇ₜ Q`. -/
theorem leadsTo_always_eventually : ((P ⇝ₜ Q) ∧ₜ (□ₜ ◇ₜ P)) ⊆ (□ₜ ◇ₜ Q) :=
  fun τ ⟨h, hP⟩ m hm => leadsTo_eventually _ ⟨leadsTo_subset_always τ h m hm, hP m hm⟩

theorem leadsTo_trans : ((P ⇝ₜ Q) ∧ₜ (Q ⇝ₜ R)) ⊆ (P ⇝ₜ R) :=
  fun τ ⟨h₁, h₂⟩ m hm hP => leadsTo_eventually _ ⟨leadsTo_subset_always τ h₂ m hm, h₁ m hm hP⟩

/-- A stronger trigger, by an implication that always holds. -/
theorem leadsTo_mono_always_left : ((□ₜ (P' →ₜ P)) ∧ₜ (P ⇝ₜ Q)) ⊆ (P' ⇝ₜ Q) :=
  subset_trans (and_mono leadsTo_of_always_imp (subset_refl _)) leadsTo_trans

/-- A weaker goal, by an implication that always holds. -/
theorem leadsTo_mono_always_right : ((P ⇝ₜ Q) ∧ₜ (□ₜ (Q →ₜ Q'))) ⊆ (P ⇝ₜ Q') :=
  subset_trans (and_mono (subset_refl _) leadsTo_of_always_imp) leadsTo_trans

/-- A disjunction of triggers. -/
theorem or_leadsTo : ((P ⇝ₜ R) ∧ₜ (Q ⇝ₜ R)) ⊆ ((P ∨ₜ Q) ⇝ₜ R) :=
  fun _ ⟨h₁, h₂⟩ m hm hPQ => hPQ.elim (h₁ m hm) (h₂ m hm)

/-! ## Absolute triggers

Leads-to is not absolute in general: the trigger may hold at a position and not after it.  With
an absolute trigger it is the implication `P →ₜ □ₜ ◇ₜ Q`, which is absolute. -/

theorem leadsTo_iff_of_absolute (hP : Absolute P) {τ : Trace C} :
    (P ⇝ₜ Q) τ ↔ (P →ₜ □ₜ ◇ₜ Q) τ :=
  ⟨fun h hP' m hm => h m hm ((hP τ m).mp hP'), fun h m hm hP' => h ((hP τ m).mpr hP') m hm⟩

theorem absolute_leadsTo (hP : Absolute P) : Absolute (P ⇝ₜ Q) := fun τ m =>
  (leadsTo_iff_of_absolute hP).trans
    ((absolute_imp hP absolute_always_eventually τ m).trans (leadsTo_iff_of_absolute hP).symm)

/-! ## Leads-to with an exception

`P ⇝ₜ (Q ∨ₜ X)`: wherever `P` holds, the goal `Q` or the exception `X` holds then or later. -/

theorem leadsTo_or_of_leadsTo : (P ⇝ₜ Q) ⊆ (P ⇝ₜ (Q ∨ₜ X)) :=
  leadsTo_mono (subset_refl _) or_intro_left

/-- Transitivity that keeps the exception: the chain ends where the exception comes. -/
theorem leadsTo_or_trans : ((P ⇝ₜ (Q ∨ₜ X)) ∧ₜ (Q ⇝ₜ (R ∨ₜ X))) ⊆ (P ⇝ₜ (R ∨ₜ X)) := by
  intro τ ⟨h₁, h₂⟩
  refine leadsTo_iff.mpr fun n hn hP => ?_
  obtain ⟨m, hnm, hQ | hX⟩ := leadsTo_iff.mp h₁ n hn hP
  · obtain ⟨k, hmk, hR⟩ := leadsTo_iff.mp h₂ m (Nat.le_trans hn hnm) hQ
    exact ⟨k, Nat.le_trans hnm hmk, hR⟩
  · exact ⟨m, hnm, .inr hX⟩

theorem leadsTo_or_mono (h₁ : Q ⊆ Q') (h₂ : X ⊆ X') :
    (P ⇝ₜ (Q ∨ₜ X)) ⊆ (P ⇝ₜ (Q' ∨ₜ X')) :=
  leadsTo_mono (subset_refl _) (or_mono h₁ h₂)

/-- Where the exception never holds, the plain form. -/
theorem leadsTo_of_leadsTo_or : ((P ⇝ₜ (Q ∨ₜ X)) ∧ₜ (□ₜ ¬ₜ X)) ⊆ (P ⇝ₜ Q) := by
  intro τ ⟨h, hX⟩
  refine leadsTo_iff.mpr fun n hn hP => ?_
  obtain ⟨m, hnm, hQ | hXm⟩ := leadsTo_iff.mp h n hn hP
  · exact ⟨m, hnm, hQ⟩
  · exact (hX m (Nat.le_trans hn hnm) hXm).elim

/-- Where the exception eventually stops, the plain form from some position on. -/
theorem eventually_leadsTo_of_leadsTo_or :
    ((P ⇝ₜ (Q ∨ₜ X)) ∧ₜ (◇ₜ □ₜ ¬ₜ X)) ⊆ (◇ₜ (P ⇝ₜ Q)) := by
  intro τ ⟨h, hX⟩
  obtain ⟨n, hn, hX⟩ := eventually_iff.mp hX
  exact eventually_iff.mpr ⟨n, hn, leadsTo_of_leadsTo_or _ ⟨leadsTo_subset_always τ h n hn, hX⟩⟩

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
