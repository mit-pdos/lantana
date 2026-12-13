/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.EraRegistry
public import Lantana.ToyMach.Invariants

/-! # ToyMach: the power cut on the crash registry of an era

The power thread is the killer of the era's group: in the cut's step the registry of the era
discharges the promises of its three threads with the fact that the era is over, and hands in
their nodes (`wpPower_cut_era`, on `CrashRegistry.crash_open` and
`CrashRegistry.crash_close_si`).  The registries' namespaces are apart from those of the toy's
other invariants (`eraRegN_subset_diff_eventsN`, `eraRegN_subset_diff_sendN`).
See `docs/toymach.md`, §7. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure Lantana.TrProp
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)

/-! ## Namespaces -/

/-- The eras' registries are apart from the global invariant on the events. -/
theorem eraRegN_subset_diff_eventsN (g : Nat) : (↑(eraRegN.@g) : CoPset) ⊆ ⊤ \ ↑eventsN := by
  intro p hp
  refine LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint toyN (by decide : "era_reg" ≠ "events") p
    ⟨nclose_subseteq eraRegN g p hp, h'⟩

/-- The eras' registries are apart from the eras' invariants on what was sent. -/
theorem eraRegN_subset_diff_sendN (g g' : Nat) :
    (↑(eraRegN.@g) : CoPset) ⊆ ⊤ \ ↑(sendN.@g') := by
  intro p hp
  refine LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint toyN (by decide : "era_reg" ≠ "send") p
    ⟨nclose_subseteq eraRegN g p hp, nclose_subseteq sendN g' p h'⟩

/-- The eras' registries are apart from the eras' formulas on the reservation. -/
theorem eraRegN_subset_diff_resvN (g g' : Nat) :
    (↑(eraRegN.@g) : CoPset) ⊆ ⊤ \ ↑(resvN.@g') := by
  intro p hp
  refine LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint toyN (by decide : "era_reg" ≠ "resv") p
    ⟨nclose_subseteq eraRegN g p hp, nclose_subseteq resvN g' p h'⟩

variable {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _}
  [LogicG PROP GS Nm K] [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS]
  [ToyGS_gen GS] [EraLabels_gen PROP] {rh gh : lwp.Hyp_gen Expr Val PROP}

/-! ## The cut -/

/-- **The power thread at a cut, with the era's registry**: the caller takes the mask from `⊤`
to `E`, which keeps the registry's namespace, and gets the power mirror at the next generation,
off, with the fact that era `g` is over; in the cut's step the registry discharges the promises
of the era's threads with that fact and hands in their nodes; the content of the registry is
stored under the label `ce`. -/
theorem wpPower_cut_era (i : ThreadId) (g : Nat) (γr : CrashRegistry.Names) (E : CoPset)
    (hE : ↑(eraSpec (PROP := PROP) g).N ⊆ E) {ce : K}
    [Stored (CrashRegistry.content (eraSpec (PROP := PROP) g) γr) ce] :
    CrashRegistry.registry (eraSpec g) γr ⊢@{PROP}
      CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗ powerVar g true -∗
      (∀ es, ⌜Eras es g true⌝ -∗ eventsVar es ={⊤, E}=∗
        |={E, ⊤}=> eventsVar (es ++ [.powerOff]) ∗
          (powerVar (g + 1) false -∗ eraOver g -∗ wpPower i gh gh)) -∗
      wpPower i rh gh := by
  iintro #R Hmem Hp H
  unfold wpPower
  iapply lwp_lift_step_gen_si_late_owned rfl
  iintro %K %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl, Hh⟩
  icases stateMirrors_cut $$ Hp Hm with ⟨%⟨rfl, hp⟩, He, Hg, Hm⟩
  icases ledger_acc_power hi $$ Hl with ⟨HG, Hl⟩
  have heras : Eras es σ.gen true := hp ▸ hS.eras
  imod H $$ %es %heras He with H
  imod CrashRegistry.crash_open hE $$ R Hmem with (⟨#HD, -⟩ | ⟨%tags, -, Hc⟩)
  · rw [eraSpec_dead]
    ihave %h := genAuth_eraOver $$ Hg HD
    exact absurd h (Nat.lt_irrefl _)
  imodintro
  isplitr
  · ipureintro
    exact reducible_power
  iintro %es' %e₂ %σ₂ %efs %hstep
  have hstep' := hstep
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (primStep_power_iff_of_pow_eq_true hp).1 hstep
  imod Fair.countsOn_false (PROP := PROP) (fun _ : Idx => 0) with Hc₀
  imodintro
  iexists ∅, ∅
  iframe HG
  isplitr
  · ileft
    isplitr
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  iexists ∅, ∅, (fun _ : Idx => False), (fun _ => 0)
  iframe Hc₀
  isplitr
  · ipureintro
    exact fun f hf hen => power_not_enabled hi f hf hen
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - - - -
  imod genAuth_update $$ Hg with ⟨Hg, #Ho⟩
  ihave #HD : (eraSpec (PROP := PROP) σ.gen).dead $$ [Ho]
  · rw [eraSpec_dead]
    iexact Ho
  have hcut := Shape.crashed_cut_eq hi hp hstep' hS.shape
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero] at hcut ⊢
  rw [hcut]
  have hφ : ∀ j, j < tp.length → 3 * σ.gen + 1 ≤ j ∧ j < 3 * σ.gen + 4 →
      j ∈ [3 * σ.gen + 1, 3 * σ.gen + 2, 3 * σ.gen + 3] := by
    intro j _ ⟨h₁, h₂⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  iapply CrashRegistry.crash_close_si_at (E₁ := ⊤) (fun _ _ => CoPset.mem_full)
    (fun t => guarAt_eraOver_goal σ.gen t) hφ $$ Hc Ho HD
  imod H with ⟨He, Hk⟩
  imod Hm $$ %_ He Hg with ⟨Hp, Hm⟩
  imodintro
  rw [stateInterp_eq]
  have hH : haltedMirror (PROP := PROP) tp ⊢ haltedMirror (tp.set i .power) := by
    simpa using haltedMirror_step (PROP := PROP) hi hstep'
  isplitl [Hm Hl HG Hh]
  · isplitr
    · ipureintro
      simpa using hS.step hi hstep'
    iframe Hm
    isplitl [Hl HG]
    · iapply Hl $$ HG
    · iapply hH $$ Hh
  iintro #Ho' - -
  imodintro
  isplitl
  · iapply Hk $$ Hp Ho'
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

end Lantana.ToyMach
