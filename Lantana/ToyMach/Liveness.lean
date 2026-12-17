/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Safety
public import Lantana.ToyMach.BytesLive
public import Lantana.Trace.CrashRegistry.Traces

/-! # ToyMach: the two liveness properties

The logic's side of `secHaltsLive` and `bytesLive`, from the reading of the global formula: the
secondaries' promises give `secHaltsOrOver` and the device's give `devPopsOrOver`.  On a behavior
they give `secHaltsLive` and `bytesLive`, and their plain form where the power eventually stays
on.  The toy's theorem is in `Lantana.ToyMach.System.Liveness`.
See `docs/toymach.md`, §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris
open scoped Lantana.TrProp

/-- The trace reading of the secondaries' promises: whenever era `g` is live, eventually the
secondary of generation `g` has halted or generation `g` is over; for every `g`. -/
def secHaltsOrOver : TrProp (EventCfg Expr State Event) := fun τ =>
  ∀ g, ((TrProp.state fun σ _ => σ.Live g) ⇝ₜ
    (TrProp.state (fun _ tp => SecHalted g tp) ∨ₜ TrProp.state fun σ _ => g < σ.gen)) τ

/-- The logic's side of `secHaltsLive`. -/
theorem always_toySpec_external_subset_secHaltsOrOver :
    (□ₜ toySpec) ⊆ secHaltsOrOver := by
  intro τ h g
  refine CrashRegistry.leadsTo_of_groups (fun g' => eraReadings g')
    (D := TrProp.state fun σ _ => σ.pow = false) (fun g' => TrProp.state fun σ _ => σ.gen = g')
    ?_ ?_ τ (TrProp.always_mono ?_ τ h)
  · rintro τ' ⟨hD, hT⟩
    have hD : τ'.now.cfg.2.pow = false := hD
    have hT : τ'.now.cfg.2.Live g := hT
    rw [hT.1] at hD
    cases hD
  · rintro g' τ' ⟨hs, hc, hT⟩
    have hT : τ'.now.cfg.2.Live g := hT
    obtain rfl : g' = g := (show τ'.now.cfg.2.gen = g' from hc).symm.trans hT.2
    by_cases hh : SecHalted g' τ'.now.cfg.1
    · exact TrProp.eventually_intro τ' (.inl hh)
    refine CrashRegistry.eventually_of_spec (fun t => t = Promise.secHalts)
      (T := TrProp.state fun _ tp => ¬ SecHalted g' tp) ?_ ?_ ?_ τ' ⟨hs, hh⟩
    · rintro tags τ'' ⟨⟨hl | ⟨k, hk⟩, -⟩, hn⟩
      · exact absurd hl hn
      · exact ⟨k, _, hk, rfl⟩
    · rintro t rfl τ'' hg
      exact hg
    · rintro τ'' ⟨hd, -⟩
      exact TrProp.eventually_intro τ'' (.inr hd)
  · rintro τ' ⟨-, hp | ⟨g', hg, -, hs⟩⟩
    · exact .inl hp
    · exact .inr ⟨g', hg, TrProp.always_elim τ' hs⟩

/-- The logic's side of `bytesLive`. -/
theorem always_toySpec_external_subset_devPopsOrOver :
    (□ₜ toySpec) ⊆ devPopsOrOver := by
  intro τ h g e
  refine CrashRegistry.leadsTo_of_groups (fun g' => eraReadings g')
    (D := TrProp.state fun σ _ => σ.pow = false) (fun g' => TrProp.state fun σ _ => σ.gen = g')
    ?_ ?_ τ (TrProp.always_mono ?_ τ h)
  · rintro τ' ⟨hD, hT, -⟩
    have hD : τ'.now.cfg.2.pow = false := hD
    have hT : τ'.now.cfg.2.Live g := hT
    rw [hT.1] at hD
    cases hD
  · rintro g' τ' ⟨hs, hc, hT⟩
    have hl : τ'.now.cfg.2.Live g := hT.1
    obtain rfl : g' = g := (show τ'.now.cfg.2.gen = g' from hc).symm.trans hl.2
    refine CrashRegistry.eventually_of_spec (fun t => t = Promise.devPops e)
      (T := TrProp.stateEvents fun σ es _ =>
        σ.Live g' ∧ (openBytes es).length = e ∧ σ.m.queue ≠ []) ?_ ?_ ?_ τ' ⟨hs, hT⟩
    · rintro tags τ'' ⟨⟨-, hk⟩, hl, he, -⟩
      obtain ⟨k, hk⟩ := hk hl
      exact ⟨k, _, hk, congrArg Promise.devPops he⟩
    · rintro t rfl τ'' hg
      exact hg
    · rintro τ'' ⟨hd, -⟩
      exact TrProp.eventually_intro τ'' (.inr hd)
  · rintro τ' ⟨-, hp | ⟨g', hg, -, hs⟩⟩
    · exact .inl hp
    · exact .inr ⟨g', hg, TrProp.always_elim τ' hs⟩

variable {τ : Trace (EventCfg Expr State Event)}

/-- `secHaltsLive` on a behavior: "or generation `g` is over" becomes "or the power is off". -/
theorem secHaltsLive_of_secHaltsOrOver (hbeh : isBehavior τ) (h : secHaltsOrOver τ) :
    secHaltsLive τ :=
  fun g => leadsTo_or_powerOff_of_leadsTo_or_gen_lt hbeh (TrProp.subset_refl _) (h g)

/-- `secHaltsLive` in the plain form, where the power eventually stays on. -/
theorem eventually_forall_leadsTo_of_secHaltsLive (h : secHaltsLive τ)
    (hon : (◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => σ.pow = false) τ) :
    (◇ₜ (∀ₜ g, (TrProp.state fun σ _ => σ.Live g) ⇝ₜ
      TrProp.state fun _ tp => SecHalted g tp)) τ :=
  TrProp.eventually_forall_leadsTo_of_forall_leadsTo_or τ ⟨h, hon⟩

/-- `secHaltsLive` and `bytesLive` in the plain form, where the power eventually stays on. -/
theorem eventually_plain_of_live (h₄ : secHaltsLive τ) (h₅ : bytesLive τ)
    (hon : (◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => σ.pow = false) τ) :
    (◇ₜ ((∀ₜ g, (TrProp.state fun σ _ => σ.Live g) ⇝ₜ TrProp.state fun _ tp => SecHalted g tp) ∧ₜ
      ∀ₜ g n, (TrProp.stateEvents fun σ es _ =>
          σ.Live g ∧ n < (openBytes es).length + σ.m.queue.length)
        ⇝ₜ TrProp.stateEvents fun σ es _ => σ.Live g ∧ n < (openBytes es).length)) τ := by
  obtain ⟨m, hm, h⟩ := TrProp.eventually_iff.mp
    (TrProp.eventually_forall_leadsTo_of_forall_leadsTo_or (C := EventCfg Expr State Event)
      (α := Nat ⊕ (Nat × Nat))
      (P := Sum.elim (fun g => TrProp.state fun σ _ => σ.Live g) fun p =>
        TrProp.stateEvents fun σ es _ =>
          σ.Live p.1 ∧ p.2 < (openBytes es).length + σ.m.queue.length)
      (Q := Sum.elim (fun g => TrProp.state fun _ tp => SecHalted g tp) fun p =>
        TrProp.stateEvents fun σ es _ => σ.Live p.1 ∧ p.2 < (openBytes es).length)
      τ ⟨fun | .inl g => h₄ g | .inr p => h₅ p.1 p.2, hon⟩)
  exact TrProp.eventually_iff.mpr ⟨m, hm, fun g => h (.inl g), fun g n => h (.inr (g, n))⟩

end Lantana.ToyMach
