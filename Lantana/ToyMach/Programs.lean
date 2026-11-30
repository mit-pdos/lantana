/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Invariants

/-! # ToyMach: the programs

The weakest preconditions of the toy's four threads, from the instruction rules and the base
lemmas, with the invariants of `Lantana.ToyMach.Invariants`: the primary (`primaryProg_spec`),
the secondary (`secondaryProg_spec`), the device (`dev_spec`) and the power thread
(`power_spec`); and the start (`toy_start`), the premise of `toy_adequacy` for the global
formula's reading, always.
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.TrSpec

/-! ## Namespaces -/

theorem sendN_subset (g : Nat) : (↑(sendN.@g) : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

theorem resvN_subset (g : Nat) : (↑(resvN.@g) : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

theorem eventsN_subset : (↑eventsN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

/-- The global invariant is apart from the eras' invariants on what was sent. -/
theorem eventsN_subset_diff_sendN (g : Nat) : (↑eventsN : CoPset) ⊆ ⊤ \ ↑(sendN.@g) := by
  intro p hp
  refine Iris.Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint toyN (by decide : "events" ≠ "send") p
    ⟨hp, nclose_subseteq sendN g p h'⟩

/-! ## The events -/

/-- A pop keeps the events well formed: the bytes emitted followed by the queue are what was
sent, a prefix of `1, 2`. -/
theorem EraBytes.pop {es : List Event} {g : Nat} {bs q sent : List Nat}
    (h : EraBytes es g (some bs)) (hq : bs ++ q = sent) (hs : sent <+: [1, 2]) :
    EraBytes (es ++ popEvents q) g (some (bs ++ q.take 1)) := by
  cases q with
  | nil => simpa [popEvents] using h
  | cons b q =>
    simp only [popEvents, List.take_succ_cons, List.take_zero]
    refine .byteOut b ?_ h
    rw [← hq] at hs
    exact (List.prefix_append_right_inj bs |>.mpr (List.prefix_cons_inj b |>.mpr
      List.nil_prefix)).trans hs

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
/-- The mirrors of an era at a reset machine. -/
theorem eraMirror_reset (γs : EraNames) :
    eraMirror (GF := GF) γs MState.reset =
      iprop(storesHalf γs [0] ∗ resvVar γs none ∗ queueVar γs []) :=
  rfl

section Threads

variable [TemporalInterp Expr State Event GF]

/-! ## The primary -/

/-- **The primary** sends `1` and `2` through the era's invariant on what was sent, stores `1`
with its half of the stores, and halts. -/
theorem primaryProg_spec (g : Nat) (γs : EraNames) (γ : GName) :
    sendInv g γs γ ⊢@{IProp GF} sentVar γ [] -∗ storesHalf γs [0] -∗
      wpHart γs g .primary primaryProg := by
  have hN := sendN_subset g
  iintro #Hs Hp Hl
  unfold primaryProg
  iunfold sendInv at Hs
  iapply wpHart_send_acc
  iinv Hs with HS Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iunfold sendContent at HS
  icases HS with ⟨%q, %bs, %sent, Hq, Hb, Hsent, %⟨hsent, -⟩⟩
  iexists q
  iframe Hq
  iintro - Hq
  imod sentVar_update _ _ _ [1] $$ Hsent Hp with ⟨%h, Hsent, Hp⟩
  subst h
  imod Hclose
  imod Hclose₁ $$ [Hq Hb Hsent] with -
  · inext
    iunfold sendContent
    iexists q ++ [1], bs, [1]
    iframe Hq Hb Hsent
    ipureintro
    refine ⟨?_, ⟨[2], rfl⟩⟩
    rw [← List.append_assoc, hsent, List.nil_append]
  imodintro
  iapply wpHart_send_acc
  iinv Hs with HS Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iunfold sendContent at HS
  icases HS with ⟨%q, %bs, %sent, Hq, Hb, Hsent, %⟨hsent, -⟩⟩
  iexists q
  iframe Hq
  iintro - Hq
  imod sentVar_update _ _ _ [1, 2] $$ Hsent Hp with ⟨%h, Hsent, Hp⟩
  subst h
  imod Hclose
  imod Hclose₁ $$ [Hq Hb Hsent] with -
  · inext
    iunfold sendContent
    iexists q ++ [2], bs, [1, 2]
    iframe Hq Hb Hsent
    ipureintro
    refine ⟨?_, List.prefix_refl _⟩
    rw [← List.append_assoc, hsent]
    rfl
  imodintro
  iapply wpHart_store $$ Hl
  inext
  iintro - -
  iapply wpHart_halt

/-! ## The secondary -/

/-- **The secondary** loops: it takes the reservation and frees it through the era's formula on
the reservation, loads in between, and halts once it has read `1`. -/
theorem secondaryProg_spec (g : Nat) (γs : EraNames) :
    resvAlways g γs ⊢@{IProp GF} wpHart γs g .secondary secondaryProg := by
  have hN := resvN_subset g
  iintro #Hr
  iunfold resvAlways at Hr
  unfold secondaryProg
  iloeb as IH
  iapply wpHart_jump
  inext
  iintro -
  simp only [code]
  iapply wpHart_reserve_acc
  iinv Hr with HR Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iunfold resvContent at HR
  icases HR with ⟨#Hn, %r, Hv, -⟩
  iexists r
  iframe Hv
  iintro - Hv
  imod Hclose
  imod Hclose₁ $$ [Hv] with -
  · inext
    iunfold resvContent
    iframe Hn
    iexists _
    iframe Hv
    ipureintro
    exact fun h => nomatch h
  imodintro
  iapply wpHart_load
  inext
  iintro %l %t %v %_ - -
  iapply wpHart_release_acc
  iinv Hr with HR Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iunfold resvContent at HR
  icases HR with ⟨#Hn, %r, Hv, -⟩
  iexists r
  iframe Hv
  iintro - Hv
  imod Hclose
  imod Hclose₁ $$ [Hv] with -
  · inext
    iunfold resvContent
    iframe Hn
    iexists _
    iframe Hv
    ipureintro
    exact fun h => nomatch h
  imodintro
  by_cases hv : v = 1
  · rw [ite_eq_left hv]
    iapply wpHart_halt
  · rw [ite_eq_right hv]
    iexact IH

/-! ## The device -/

/-- **The device** loops: at its pop arm it opens the era's invariant on what was sent and the
global formula, whose content stays under the later until the step is taken. -/
theorem dev_spec (g : Nat) (γs : EraNames) (γ : GName) :
    sendInv g γs γ ⊢@{IProp GF} toyAlways -∗ wpDev γs g .top := by
  have hN := sendN_subset g
  have hN' := eventsN_subset_diff_sendN g
  iintro #Hs #Ht
  iunfold sendInv at Hs
  iunfold toyAlways at Ht
  iloeb as IH
  iapply wpDev_top
  inext
  iintro %d %hd -
  rcases hd with rfl | rfl
  · iexact IH
  iapply wpDev_pop_acc
  iinv Hs with HS Hclose₁
  iinv Ht with HT Hclose₂
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iunfold sendContent at HS
  icases HS with ⟨%q, %bs, %sent, Hq, Hb, Hsent, %⟨hsent, hpre⟩⟩
  iunfold toyContent at HT
  icases HT with ⟨%es, %g', He, Ho⟩
  iexists q, bs, es
  iframe Hq Hb He
  iintro %⟨heras, hbs⟩ - Hq Hb He
  icases Ho with (%ho | ⟨%bs', %γs', %ho, #Hr⟩)
  · cases (ho.of_eras_true heras).2
  obtain ⟨rfl, hbs'⟩ := ho.of_eras_true heras
  obtain rfl : bs' = bs := by
    rw [hbs]
    exact Option.some.inj hbs'
  imod Hclose
  imod Hclose₂ $$ [He] with -
  · inext
    iunfold toyContent
    iexists es ++ popEvents q, g'
    iframe He
    iright
    iexists bs' ++ q.take 1, γs'
    iframe Hr
    ipureintro
    exact ho.pop hsent hpre
  imod Hclose₁ $$ [Hq Hb Hsent] with -
  · inext
    iunfold sendContent
    iexists q.tail, bs' ++ q.take 1, sent
    iframe Hq Hb Hsent
    ipureintro
    refine ⟨?_, hpre⟩
    rw [List.append_assoc, ← List.drop_one, List.take_append_drop, hsent]
  imodintro
  iexact IH

end Threads

/-! ## The power thread -/

/-- **The power thread** alternates power-on and cut.  The power-on opens the global formula
before the step; after it, it allocates the era's ghost variable for what was sent, the era's
invariant on it and the era's formula on the reservation, closes the global formula in the open
case with that formula's record, and hands the three forked threads their resources.  The cut
closes the global formula in the closed case. -/
theorem power_spec (i : ThreadId) (g : Nat) :
    toyAlways ⊢@{IProp GF} powerVar g false -∗ wpPower i := by
  have hN := eventsN_subset
  iintro #Ht Hp
  iunfold toyAlways at Ht
  iloeb as IH generalizing %g
  iapply wpPower_on $$ Hp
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
  · icases Ho with (%ho₁ | ⟨%bs, %γs', %ho₁, -⟩)
    · obtain ⟨hg, -⟩ := ho₁.of_eras_false heras
      ipureintro
      rw [← hg]
      exact ho₁
    · cases (ho₁.of_eras_false heras).2
  imodintro
  iframe He
  iintro %γs #Hera Hμ Hb Hp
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
    icases Hera with ⟨#Hn, -⟩
    iexact Hn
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
  imod Hclose
  imod Hclose₁ $$ [He'] with -
  · inext
    iunfold toyContent
    iexists es ++ [.powerOn], g
    iframe He'
    iright
    iexists [], γs
    iframe Hr
    ipureintro
    exact .powerOn ho
  imodintro
  isplitl [Hsent' Hl]
  · iapply primaryProg_spec $$ Hs Hsent' Hl
  isplitr
  · iapply secondaryProg_spec $$ Hr
  isplitr
  · iapply dev_spec $$ Hs []
    iunfold toyAlways
    iexact Ht
  iapply wpPower_cut i g γs $$ Hera Hp
  iintro %es₁ %heras₁ He₁
  iinv Ht with HT Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro -
  iunfold toyContent at HT
  icases HT with ⟨%es₂, %g₂, He₂, Ho₂⟩
  imod eventsVar_update _ _ (es₁ ++ [.powerOff]) $$ He₁ He₂ with ⟨%h, He₁, He₂⟩
  subst h
  ihave %⟨bs, ho₂⟩ : ⌜∃ bs, EraBytes es₁ g (some bs)⌝ $$ [Ho₂]
  · icases Ho₂ with (%ho₁ | ⟨%bs, %γs', %ho₁, -⟩)
    · cases (ho₁.of_eras_true heras₁).2
    · obtain ⟨hg, -⟩ := ho₁.of_eras_true heras₁
      ipureintro
      rw [← hg]
      exact ⟨bs, ho₁⟩
  imod Hclose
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
