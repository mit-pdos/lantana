/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.EraRegistry
public import Lantana.ToyMach.Invariants

/-! # ToyMach: the power cut on the crash registry of an era

The power thread is the killer of the era's group: its cut crashes the era's three threads, and
the registry of the era hands it, in the cut's step, what discharges their promises
(`wpPower_cut_era`).  Before the step, the caller's update takes the mask from `⊤` to a mask `E`
that keeps the registry's namespace; then the registry is opened, the nodes of the members and
the promises' shares are taken out, and the mask comes down to empty (`CrashRegistry.crash_open`).
The registry cannot be dead: the power thread's half of the power mirror pins the generation at
`g`, and the dead state says that it is past `g`.  After the step, the generation's lower bound
advances, which gives the fact that era `g` is over; with it the registry is closed dead, the
caller's closing runs from `E` to `⊤` and returns the events after the cut, from which the
state interpretation after the step is built, the forest is discharged with that fact, and the
members' emptied nodes are handed in as the nodes of the threads that the cut crashes
(`CrashRegistry.crash_close_si`).

The registries' namespaces are apart from those of the toy's other invariants
(`eraRegN_subset_diff_eventsN`, `eraRegN_subset_diff_sendN`, `eraRegN_subset_diff_resvN`).  A
model update here is at the registry's interpretation of the temporal layer, `regTemporalInterp`.
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure Lantana.TrSpec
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

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/-- The dead state of an era's group: the era is over. -/
theorem eraSpec_dead (g : Nat) : (eraSpec (GF := GF) g).dead = eraOver g := rfl

/-! ## The cut -/

/-- **The power thread at a cut, with the era's registry**: the caller is handed half of the
events so far, which parse as eras with era `g` open, and takes the mask from `⊤` to `E`, which
keeps the registry's namespace; after a later and with `£ 1`, it takes the mask back to `⊤`,
gives the events back with `powerOff` appended, and gets the power mirror at the next
generation, off, and the fact that era `g` is over.  In the cut's step the registry, with the
outer half of the record of its members, discharges the promises of the era's threads with that
fact and hands in their nodes. -/
theorem wpPower_cut_era (i : ThreadId) (g : Nat) (γr : CrashRegistry.Names) (E : CoPset)
    (hE : ↑(eraSpec (GF := GF) g).N ⊆ E) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF}
      CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗ powerVar g true -∗
      (∀ es, ⌜Eras es g true⌝ -∗ eventsVar es ={⊤, E}=∗
        ▷ (£ 1 ={E, ⊤}=∗ eventsVar (es ++ [.powerOff]) ∗
          (powerVar (g + 1) false -∗ eraOver g -∗ wpPower i))) -∗
      wpPower i := by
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
  imod Fair.countsOn_false (GF := GF) (fun _ : Idx => 0) with Hc₀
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
  iapply (alc_credits (Ordinals.Ordinal.ofNat 1)).mpr
  iapply alc_later.mpr
  iapply alc_intro
  inext
  iintro Hcr
  imod genAuth_update $$ Hg with ⟨Hg, #Ho⟩
  ihave #HD : (eraSpec (GF := GF) σ.gen).dead $$ [Ho]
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
  iapply CrashRegistry.crash_close_si (E₁ := ⊤) (fun _ _ => CoPset.mem_full)
    (guar_eraOver_goal σ.gen) hφ $$ Hc Ho HD
  imod H $$ Hcr with ⟨He, Hk⟩
  imod Hm $$ %_ He Hg with ⟨Hp, Hm⟩
  imodintro
  rw [stateInterp_eq]
  have hH : haltedMirror (GF := GF) tp ⊢ haltedMirror (tp.set i .power) := by
    simpa using haltedMirror_step (GF := GF) hi hstep'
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
