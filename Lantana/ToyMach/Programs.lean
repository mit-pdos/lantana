/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Invariants

/-! # ToyMach: the programs

The weakest preconditions of the toy's forked threads, from the instruction rules, with the
invariants of `Lantana.ToyMach.Invariants`.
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

end Lantana.ToyMach
