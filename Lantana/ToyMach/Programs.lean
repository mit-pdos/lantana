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
`Lantana.ToyMach.Device`); and the start (`toy_start`), the premise of `toy_adequacy` for the
global formula's reading, always.
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.TrSpec

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
/-- The mirrors of an era at a reset machine. -/
theorem eraMirror_reset (γs : EraNames) :
    eraMirror (GF := GF) γs MState.reset =
      iprop(storesHalf γs [0] ∗ resvVar γs none ∗ queueVar γs []) :=
  rfl

/-! ## The power thread -/

/-- **The power thread** alternates power-on and cut.  The power-on opens the global formula
before the step; after it, it allocates the era's ghost variable for what was sent, the era's
invariant on it with the quarter of the bytes emitted that the power-on hands out, the era's
formula on the reservation and its invariant on the flag, closes the global formula in the open
case with the records of the era's formula and of its crash registry, and gives the two harts and
the device their weakest preconditions with their promises.  The cut opens the global formula at
a mask that keeps the registry's namespace, and closes it in the closed case. -/
theorem power_spec (i : ThreadId) (g : Nat) :
    toyAlways ⊢@{IProp GF} powerVar g false -∗ wpPower i := by
  have hN := eventsN_subset
  iintro #Ht Hp
  iunfold toyAlways at Ht
  iloeb as IH generalizing %g
  iapply wpPower_on_era i g primaryReserve secondaryReserve deviceReserve $$ Hp
  iintro %es %heras He
  iinv Ht with HT Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro -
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
  · inext
    iunfold sendContent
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
  imod alwaysIGuar_alloc (E := ∅) (N := resvN.@g) (P := resvContent g γs) (G := resvSpec g)
    $$ [] [Hv] with #Hr
  · inext
    iapply guar_resvContent
  · inext
    iunfold resvContent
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
  · inext
    iunfold toyContent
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
  inext
  iintro -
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
  · inext
    iunfold toyContent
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

/-- **The start**: the premise of `toy_adequacy` for the global formula's reading, always.  The
global formula is allocated from the events, none yet, and the power thread runs from its half
of the power mirror. -/
theorem toy_start (c : Fuel) :
    ⊢@{IProp GF} £ₒ c -∗ powerVar 0 false -∗ eventsVar [] -∗
      |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ □ₛ toySpec) ∗ P ∗ (P -∗ |={⊤}=>m wpPower 0) := by
  iintro - Hp He
  imod alwaysIGuar_alloc (E := ⊤) (N := eventsN) (P := toyContent) (G := toySpec) $$ [] [He]
    with #Ht
  · inext
    iapply guar_toyContent
  · inext
    iunfold toyContent
    iexists [], 0
    iframe He
    ileft
    ipureintro
    exact .nil
  imodintro
  iexists toyAlways
  isplitr
  · unfold toyAlways
    iapply guar_alwaysIGuar
  isplitr
  · iunfold toyAlways
    iexact Ht
  iintro #Ht'
  imodintro
  iapply power_spec 0 0 $$ Ht' Hp

end Lantana.ToyMach
