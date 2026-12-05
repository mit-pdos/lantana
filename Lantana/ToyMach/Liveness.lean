/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Safety
public import Lantana.ToyMach.BytesLive

/-! # ToyMach: items 4 and 5, and the toy's theorem

Items 4 and 5 from the global formula's reading, always, each in two steps.  The logic's side of
each is the trace reading of a kind of promise of the eras' groups, and follows from the readings
of the groups, one generation at a time, with the escape "the power is off" and the generation as
the current group (`CrashRegistry.leadsTo_of_groups`); within a generation, the link's reading
registers a promise whose goal is the target (`CrashRegistry.eventually_of_spec`).

* Item 4 (`secHaltsLive`).  The trace reading of the secondaries' promises (`secHaltsOrOver`):
  whenever era `g` is live, eventually the secondary of `g` has halted or generation `g` is over;
  while the secondary has not halted, the link registers its promise `secHalts`
  (`always_toySpec_external_subset_secHaltsOrOver`).  On a behaviour a generation ends only by a
  cut, which turns the logic's side into item 4 (`secHaltsLive_of_secHaltsOrOver`).  Where the
  power eventually stays on, item 4 holds in the plain form from some position on
  (`eventually_forall_leadsTo_of_secHaltsLive`).
* Item 5 (`bytesLive`).  The trace reading of the device's promises (`devPopsLive`); while era
  `g` is live with `e` bytes emitted, the link registers a promise `devPops e`
  (`always_toySpec_external_subset_devPopsLive`).  On a behaviour it gives item 5
  (`bytesLive_of_devPopsLive`, `Lantana.ToyMach.BytesLive`).

The toy's theorem (`toy_theorem`): its five items, from one application of adequacy to the start
(`toy_start`); under strong fairness of the three families (`toy_theorem_of_strongFair`); and its
corollary where the power eventually stays on, items 4 and 5 in the plain form from one position
on (`toy_corollary`, by `eventually_plain_of_live`).
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris
open scoped Lantana.TrProp Lantana.TrSpec

/-- The trace reading of the secondaries' promises: whenever era `g` is live, eventually the
secondary of generation `g` has halted or generation `g` is over; for every `g`. -/
def secHaltsOrOver : TrProp (EventCfg Expr State Event) := fun τ =>
  ∀ g, ((TrProp.state fun σ _ => σ.Live g) ⇝ₜ
    (TrProp.state (fun _ tp => SecHalted g tp) ∨ₜ TrProp.state fun σ _ => g < σ.gen)) τ

variable {GF : BundledGFunctors}

/-- **The logic's side of item 4.**  Always, the global formula's reading gives that whenever era
`g` is live, eventually the secondary of `g` has halted or generation `g` is over: at each
position the power is off, or the generation is some `g'` and the reading of era `g'`'s group
holds; where era `g` is live, `g'` is `g`, and while the secondary has not halted the link's
reading registers its promise, whose goal is the target. -/
theorem always_toySpec_external_subset_secHaltsOrOver :
    (□ₛ toySpec (GF := GF)).external ⊆ secHaltsOrOver := by
  intro τ h g
  refine CrashRegistry.leadsTo_of_groups (fun g' => eraReadings (GF := GF) g')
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

/-- **The logic's side of item 5.**  Always, the global formula's reading gives the trace reading
of the device's promises: at each position the power is off, or the generation is some `g'` and
the reading of era `g'`'s group holds; where era `g` is live with `e` bytes emitted, `g'` is `g`,
and the link's reading registers a promise `devPops e`, whose goal is the target. -/
theorem always_toySpec_external_subset_devPopsLive :
    (□ₛ toySpec (GF := GF)).external ⊆ devPopsLive := by
  intro τ h g e
  refine CrashRegistry.leadsTo_of_groups (fun g' => eraReadings (GF := GF) g')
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

/-- **Item 4 on traces.**  On a behaviour, the trace reading of the secondaries' promises gives
that whenever the power is on in generation `g`, eventually the secondary of `g` has halted or the
power is off. -/
theorem secHaltsLive_of_secHaltsOrOver (hbeh : isBehavior τ) (h : secHaltsOrOver τ) :
    secHaltsLive τ :=
  fun g => leadsTo_or_powerOff_of_leadsTo_or_gen_lt hbeh (TrProp.subset_refl _) (h g)

/-- **Item 4 in the plain form.**  Where the power eventually stays on, from some position on:
whenever the power is on in generation `g`, eventually the secondary of `g` has halted; for every
`g`. -/
theorem eventually_forall_leadsTo_of_secHaltsLive (h : secHaltsLive τ)
    (hon : (◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => σ.pow = false) τ) :
    (◇ₜ (∀ₜ g, (TrProp.state fun σ _ => σ.Live g) ⇝ₜ
      TrProp.state fun _ tp => SecHalted g tp)) τ :=
  TrProp.eventually_forall_leadsTo_of_forall_leadsTo_or τ ⟨h, hon⟩

/-- **Items 4 and 5 in the plain form.**  Where the power eventually stays on, from some position
on: whenever the power is on in generation `g`, eventually the secondary of `g` has halted; and
whenever era `g` is live and has sent more than `n` bytes, eventually it has emitted more than
`n` bytes; for every `g` and `n`. -/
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

/-! ## The theorem -/

/-- **The toy's theorem.**  On every behaviour from the initial configuration that is fairly
scheduled and on which the declared assumptions hold: no thread is ever stuck; the events so far
are always well formed; while the power is on, the primary never holds the reservation; whenever
the power is on in generation `g`, eventually the secondary of `g` has halted or the power is off;
and every byte sent is eventually emitted or the power is off. -/
theorem toy_theorem (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ := by
  obtain ⟨⟨h₁, h₂, h₄, h₅⟩, h₃⟩ := toy_adequacy 0 (□ₛ toySpec)
    (eventsWellFormed ∧ₜ resvSafe ∧ₜ secHaltsOrOver ∧ₜ devPopsLive)
    (TrProp.and_intro (always_toySpec_external_subset_eventsWellFormed (GF := ToyGF))
      (TrProp.and_intro (always_toySpec_external_subset_resvSafe (GF := ToyGF))
        (TrProp.and_intro (always_toySpec_external_subset_secHaltsOrOver (GF := ToyGF))
          (always_toySpec_external_subset_devPopsLive (GF := ToyGF)))))
    τ hbeh hfair hhold hpos hinit (toy_start 0)
  exact ⟨h₃, h₁, h₂, secHaltsLive_of_secHaltsOrOver hbeh h₄, bytesLive_of_devPopsLive hbeh h₅⟩

/-- **The toy's theorem under strong fairness**: on every fairly scheduled behaviour from the
initial configuration on which every action of the three families is strongly fair. -/
theorem toy_theorem_of_strongFair (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ :=
  toy_theorem τ hbeh hfair (hold_of_strongFair hv hp ha) hpos hinit

/-- **The toy's corollary.**  On every behaviour as in the toy's theorem on which the power
eventually stays on, from some position on: whenever the power is on in generation `g`,
eventually the secondary of `g` has halted; and whenever era `g` is live and has sent more than
`n` bytes, eventually it has emitted more than `n` bytes; for every `g` and `n`. -/
theorem toy_corollary (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hon : (◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => σ.pow = false) τ) :
    (◇ₜ ((∀ₜ g, (TrProp.state fun σ _ => σ.Live g) ⇝ₜ TrProp.state fun _ tp => SecHalted g tp) ∧ₜ
      ∀ₜ g n, (TrProp.stateEvents fun σ es _ =>
          σ.Live g ∧ n < (openBytes es).length + σ.m.queue.length)
        ⇝ₜ TrProp.stateEvents fun σ es _ => σ.Live g ∧ n < (openBytes es).length)) τ :=
  have ⟨_, _, _, h₄, h₅⟩ := toy_theorem τ hbeh hfair hhold hpos hinit
  eventually_plain_of_live h₄ h₅ hon

end Lantana.ToyMach
