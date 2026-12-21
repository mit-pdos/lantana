/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.System.Invariants
public import Lantana.Extensions.CrashRegistry.Crash

/-! # ToyMach: the power cut on the crash registry of an era

The power thread is the killer of the era's group: in the cut's step the registry of the era
discharges the promises of its three threads with the fact that the era is over, and hands in
their nodes. The registries' namespaces are apart from those of the toy's other invariants.
See `docs/toymach.md`, §7.

## Main statements
`eraRegN_subset_diff_eventsN`, `eraRegN_subset_diff_sendN`, `eraRegN_subset_diff_resvN`,
`wpPower_cut_era` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana.Model
open scoped Lantana.Measure Lantana.TrProp
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)

/-! ## Namespaces -/

/-- An era's registry is apart from the global invariant on the events. -/
theorem eraRegN_subset_diff_eventsN (g : Nat) : (↑(eraRegN.@g) : NSet Name) ⊆ ⊤ \ ↑eventsN := by
  solve_ndisj

/-- An era's registry is apart from every era's invariant on what was sent. -/
theorem eraRegN_subset_diff_sendN (g g' : Nat) :
    (↑(eraRegN.@g) : NSet Name) ⊆ ⊤ \ ↑(sendN.@g') := by
  solve_ndisj

/-- An era's registry is apart from every era's formula on the reservation. -/
theorem eraRegN_subset_diff_resvN (g g' : Nat) :
    (↑(eraRegN.@g) : NSet Name) ⊆ ⊤ \ ↑(resvN.@g') := by
  solve_ndisj

variable {S : Sig} {G : S.Know} {rh gh : LConf S.Base S.GF Expr Val → S.iProp}
  [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]

/-! ## The cut -/

/-- The power thread at a cut, at a mask that keeps the registry's namespace: the caller gets the
power off at the next generation and the fact that the era is over, with which the registry
discharges the promises of the era's threads. -/
theorem wpPower_cut_era (i : ThreadId) (g : Nat) (γr : CrashRegistry.Names) (E : NSet Name)
    (hE : ↑(eraSpec S g).N ⊆ E) :
    CrashRegistry.registry (eraSpec S g) γr ⊢
      CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗ powerVar g true -∗
      (∀ es, ⌜Eras es g true⌝ -∗ eventsVar es -∗ S.fupdAt G ⊤ E (S.fupdAt G E ⊤
        iprop(eventsVar (es ++ [.powerOff]) ∗
          (powerVar (g + 1) false -∗ eraOver g -∗ S.wpPower G i gh gh)))) -∗
      S.wpPower G i rh gh := by
  iintro #R Hmem Hp H
  unfold Sig.wpPower ToyMach.wpPower
  iapply glwp_lift_step_nodes_si_late_owned rfl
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
  ihave Hc₀ := Fair.countsOn_false (fun _ : Idx => 0)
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
  ihave #HD : (eraSpec S σ.gen).dead.pred G $$ [Ho]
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
  iapply CrashRegistry.crash_close_si (E₁ := ⊤) (NSet.subset_univ _) (guar_eraOver_goal σ.gen) hφ
    $$ Hc Ho HD
  imod H with ⟨He, Hk⟩
  imod Hm $$ %_ He Hg with ⟨Hp, Hm⟩
  imodintro
  rw [stateInterp_eq]
  have hH : (haltedMirror tp : S.iProp) ⊢ haltedMirror (tp.set i .power) := by
    simpa using haltedMirror_step hi hstep'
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
