/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Harts
public import Lantana.ToyMach.Device

/-! # ToyMach: the power thread and the start

The power thread (`power_spec`), on the power-on and the cut of the eras' crash registries
(`wpPower_on_era`, `wpPower_cut_era`), which runs the two harts and the device with their
promises (`primary_spec`, `secondary_spec`, `Lantana.ToyMach.Harts`; `dev_spec_era`,
`Lantana.ToyMach.Device`); and the start (`toy_start`), the premise of `toy_adequacy_at` for the
global formula's reading, always.  The contents of the invariants, of the formulas and of the
registries are stored under labels given with their `Stored` instances, for every era.
See `docs/toymach.md`, §4.2. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.TrProp

variable {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _}
  [LogicG PROP GS Nm K] [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS]
  [ToyGS_gen GS] [EraLabels_gen PROP] {rh gh : lwp.Hyp_gen Expr Val PROP}
  {cr : Nat → EraNames → K} [∀ g γs, Stored (resvContent (PROP := PROP) g γs) (cr g γs)]
  {ce : Nat → CrashRegistry.Names → K}
  [∀ g γr, Stored (CrashRegistry.content (eraSpec (PROP := PROP) g) γr) (ce g γr)] {ct : K}
  [Stored (toyContent (PROP := PROP)) ct]
  {cs : EraNames → GName → K} [∀ γs γ, Stored (sendContent (PROP := PROP) γs γ) (cs γs γ)]
  {cf : Nat → EraNames → CrashRegistry.Names → OblId → K}
  [∀ g γs γr k, Stored (storeContent (PROP := PROP) g γs γr k) (cf g γs γr k)]

/-! ## The power thread -/

include cs cf in
/-- **The power thread** alternates power-on and cut: at the power-on it allocates the era's
invariants and formulas, closes the global formula in the open case, and gives the two harts and
the device their weakest preconditions with their promises; at the cut it closes the global
formula in the closed case; by coinduction over the eras. -/
theorem power_spec (i : ThreadId) (g : Nat) :
    toyAlways ⊢@{PROP} powerVar g false -∗ wpPower i rh gh := by
  have hN := eventsN_subset
  iintro #Ht Hp
  iunfold toyAlways at Ht
  iapply (wpPower_coind (rh := rh) (gh := gh) (i := i) (I := fun g => powerVar g false)) $$ []
    %g Hp
  iintro !> %gh' %hg #IH %g Hp
  iapply wpPower_on_era i g primaryReserve secondaryReserve deviceReserve $$ Hp
  iintro %es %heras He
  iinv Ht with HT Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iunfold toyContent at HT
  icases HT with ⟨%es', %g', He', Ho⟩
  imod eventsVar_update _ _ (es ++ [.powerOn]) $$ He He' with ⟨%h, He, He'⟩
  subst h
  ihave %ho : ⌜EraBytes es g none⌝ $$ [Ho]
  · icases Ho with (%ho₁ | ⟨%bs, %γs', %γr', %ho₁, -⟩)
    · obtain ⟨hg, -⟩ := ho₁.of_eras_false heras
      ipureintro
      rw [← hg]
      exact ho₁
    · cases (ho₁.of_eras_false heras).2
  imodintro
  iframe He
  iintro %γs %γr %k₁ %k₂ %k₃ #Hera Hμ Hb Hp #R Hmem Hp₁ Hp₂ Hp₃
  rw [eraMirror_reset]
  icases Hμ with ⟨Hl, Hv, Hq⟩
  imod sentVar_alloc with ⟨%γ, Hsent, Hsent'⟩
  imod inv_alloc (sendN.@g) ∅ (sendContent γs γ) $$ [Hq Hb Hsent] with #Hs
  · iunfold sendContent
    iexists [], [], []
    iframe Hq Hb Hsent
    ipureintro
    exact ⟨rfl, List.nil_prefix⟩
  ihave #Hs : sendInv g γs γ $$ [Hs]
  · iunfold sendInv
    iexact Hs
  ihave #Hn : eraName g γs $$ [Hera]
  · iunfold isEra at Hera
    iexact Hera
  imod alwaysIGuarAt_alloc (E := ∅) (s := Level.zero) (N := resvN.@g) (P := resvContent g γs)
    (G := resvSpec g) $$ [] [Hv] with #Hr
  · iapply guarAt_resvContent
  · iunfold resvContent
    iframe Hn
    iexists _
    iframe Hv
    ipureintro
    exact fun h => nomatch h
  ihave #Hr : resvAlways g γs $$ [Hr]
  · iunfold resvAlways
    iexact Hr
  imod storeInv_alloc g γs γr k₁ primaryReserve (E := ∅) $$ Hl Hp₁ with ⟨#HI, Hq, Hpp⟩
  imod Hclose
  imod Hclose₁ $$ [He'] with -
  · iunfold toyContent
    iexists es ++ [.powerOn], g
    iframe He'
    iright
    iexists [], γs, γr
    iframe Hr R
    ipureintro
    exact .powerOn ho
  imodintro
  isplitl [Hsent' Hq Hpp]
  · iapply primary_spec $$ R HI Hs Hsent' Hq Hpp
  isplitl [Hp₂]
  · iapply secondary_spec $$ R HI Hr Hp₂
  isplitl [Hp₃]
  · iapply dev_spec_era g γs γ γr k₃ $$ R Hs [] Hp₃
    iunfold toyAlways
    iexact Ht
  iapply wpPower_cut_era i g γr (⊤ \ ↑eventsN) (eraRegN_subset_diff_eventsN g) $$ R Hmem Hp
  iintro %es₁ %heras₁ He₁
  iinv Ht with HT Hclose₁
  imodintro
  iunfold toyContent at HT
  icases HT with ⟨%es₂, %g₂, He₂, Ho₂⟩
  imod eventsVar_update _ _ (es₁ ++ [.powerOff]) $$ He₁ He₂ with ⟨%h, He₁, He₂⟩
  subst h
  ihave %⟨bs, ho₂⟩ : ⌜∃ bs, EraBytes es₁ g (some bs)⌝ $$ [Ho₂]
  · icases Ho₂ with (%ho₁ | ⟨%bs, %γs', %γr', %ho₁, -⟩)
    · cases (ho₁.of_eras_true heras₁).2
    · obtain ⟨hg, -⟩ := ho₁.of_eras_true heras₁
      ipureintro
      rw [← hg]
      exact ⟨bs, ho₁⟩
  imod Hclose₁ $$ [He₂] with -
  · iunfold toyContent
    iexists es₁ ++ [.powerOff], g + 1
    iframe He₂
    ileft
    ipureintro
    exact .powerOff ho₂
  imodintro
  iframe He₁
  iintro Hp -
  iapply IH $$ %(g + 1) Hp

/-! ## The start -/

include cr ce ct cs cf in
/-- **The start**: the premise of `toy_adequacy_at` for the global formula's reading, always.  The
global formula is allocated from the events, none yet, and the power thread runs from its half
of the power mirror. -/
theorem toy_start :
    ⊢@{PROP} powerVar 0 false -∗ eventsVar [] -∗
      |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] □ₜ toySpec) ∗ P ∗
        (P -∗ |={⊤}=>m wpPower 0) := by
  have hG : ⊢@{PROP} toyAlways ⊨ₜ[Level.succ (Level.succ (Level.succ Level.zero))] □ₜ toySpec := by
    unfold toyAlways
    exact guarAt_alwaysIGuarAt (Level.lt_succ _)
  iintro Hp He
  imod alwaysIGuarAt_alloc (E := ⊤) (N := eventsN) (P := toyContent) (G := toySpec) $$ [] [He]
    with #Ht
  · iapply guarAt_toyContent
  · iunfold toyContent
    iexists [], 0
    iframe He
    ileft
    ipureintro
    exact .nil
  imodintro
  iexists _, toyAlways
  isplitr
  · iapply hG
  isplitr
  · iunfold toyAlways
    iexact Ht
  iintro #Ht'
  imodintro
  iapply power_spec 0 0 $$ Ht' Hp

end Lantana.ToyMach
