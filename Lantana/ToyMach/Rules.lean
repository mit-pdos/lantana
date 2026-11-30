/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.BaseLemmas

/-! # ToyMach: the rules for single instructions

One rule per instruction of a hart, from `wpHart_lift`: `wpHart_send`, `wpHart_store` (a blocked
store retries in place, by Löb induction inside the rule), `wpHart_load`, `wpHart_reserve`,
`wpHart_release`, `wpHart_jump`, `wpHart_halt`; and one per program point of the device, from
`wpDev_lift`: `wpDev_top`, `wpDev_pop`.  Each takes the halves of the mirrors that its step
changes and a continuation, which receives them after the step, under a later and with `£ 1`.
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId}

/-! ## A hart -/

/-- `send b`: the byte joins the queue. -/
theorem wpHart_send {b : Nat} {k : Prog} {q : List Nat} :
    queueVar γs q ⊢@{IProp GF} ▷ (£ 1 -∗ queueVar γs (q ++ [b]) -∗ wpHart γs g h k) -∗
      wpHart γs g h (.send b k) := by
  iintro Hq K
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq'⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro %m' %μ' %hs Hcr
  obtain ⟨rfl, rfl⟩ := HartStep.send_iff.1 hs
  imod queueVar_update _ _ _ (q ++ [b]) $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
  subst hq
  imod Hclose
  imodintro
  iunfold eraMirror
  iframe Hs Hr Hq'
  iapply K $$ Hcr Hq

/-- `store v`: the value joins the stores; while the other hart holds the reservation, the store
retries in place. -/
theorem wpHart_store {v : Nat} {k : Prog} {l : List Nat} :
    storesHalf γs l ⊢@{IProp GF} ▷ (£ 1 -∗ storesHalf γs (l ++ [v]) -∗ wpHart γs g h k) -∗
      wpHart γs g h (.store v k) := by
  iintro Hl K
  iloeb as IH
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro %m' %μ' %hs Hcr
  rcases HartStep.store_iff.1 hs with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · imod storesHalf_update _ _ _ [v] $$ Hl Hs with ⟨%hl, Hl, Hs⟩
    subst hl
    imod Hclose
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq
    iapply K $$ Hcr Hl
  · imod Hclose
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq
    iapply IH $$ Hl
    inext
    iexact K

/-- `load`: the hart reads the value `v` of some store `t`, and gets a snapshot `l` of the stores
that holds it. -/
theorem wpHart_load {k : Nat → Prog} :
    ▷ (∀ (l : List Nat) (t v : Nat), ⌜l[t]? = some v⌝ -∗ storesSnap γs l -∗ £ 1 -∗
        wpHart γs g h (k v))
      ⊢@{IProp GF} wpHart γs g h (.load k) := by
  iintro K
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  ihave #Hsn := storesHalf_snap $$ Hs
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro %m' %μ' %hs Hcr
  obtain ⟨t, v, -, hv, rfl, rfl⟩ := HartStep.load_iff.1 hs
  imod Hclose
  imodintro
  iunfold eraMirror
  iframe Hs Hr Hq
  iapply K $$ %μ.stores %t %v %hv Hsn Hcr

/-- `reserve`: the hart takes the reservation. -/
theorem wpHart_reserve {k : Prog} {r : Option HartId} :
    resvVar γs r ⊢@{IProp GF} ▷ (£ 1 -∗ resvVar γs (some h) -∗ wpHart γs g h k) -∗
      wpHart γs g h (.reserve k) := by
  iintro Hr K
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr', Hq⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro %m' %μ' %hs Hcr
  obtain ⟨rfl, rfl⟩ := HartStep.reserve_iff.1 hs
  imod resvVar_update _ _ _ (some h) $$ Hr Hr' with ⟨-, Hr, Hr'⟩
  imod Hclose
  imodintro
  iunfold eraMirror
  iframe Hs Hr' Hq
  iapply K $$ Hcr Hr

/-- `release`: the hart gives the reservation back. -/
theorem wpHart_release {k : Prog} {r : Option HartId} :
    resvVar γs r ⊢@{IProp GF} ▷ (£ 1 -∗ resvVar γs none -∗ wpHart γs g h k) -∗
      wpHart γs g h (.release k) := by
  iintro Hr K
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr', Hq⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro %m' %μ' %hs Hcr
  obtain ⟨rfl, rfl⟩ := HartStep.release_iff.1 hs
  imod resvVar_update _ _ _ none $$ Hr Hr' with ⟨-, Hr, Hr'⟩
  imod Hclose
  imodintro
  iunfold eraMirror
  iframe Hs Hr' Hq
  iapply K $$ Hcr Hr

/-- `jump l`: the hart continues with the code at `l`. -/
theorem wpHart_jump {l : Label} :
    ▷ (£ 1 -∗ wpHart γs g h (code l)) ⊢@{IProp GF} wpHart γs g h (.jump l) := by
  iintro K
  iapply wpHart_lift
  iintro %μ Hμ
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro %m' %μ' %hs Hcr
  obtain ⟨rfl, rfl⟩ := HartStep.jump_iff.1 hs
  imod Hclose
  imodintro
  iframe Hμ
  iapply K $$ Hcr

/-- `halt`: the hart loops in place for ever. -/
theorem wpHart_halt : ⊢@{IProp GF} wpHart γs g h .halt := by
  iloeb as IH
  iapply wpHart_lift
  iintro %μ Hμ
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro %m' %μ' %hs -
  obtain ⟨rfl, rfl⟩ := HartStep.halt_iff.1 hs
  imod Hclose
  imodintro
  iframe Hμ
  iexact IH

/-! ## The device -/

/-- The events of a pop of the queue `q`: its head, if any, emitted. -/
def popEvents : List Nat → List Event
  | [] => []
  | b :: _ => [.byteOut b]

/-- At its loop head the device stays or takes its pop arm. -/
theorem wpDev_top :
    ▷ (∀ d, ⌜d = .top ∨ d = .pop⌝ -∗ £ 1 -∗ wpDev γs g d) ⊢@{IProp GF} wpDev γs g .top := by
  iintro K
  iapply wpDev_lift
  iintro %μ %es %_ ⟨Hμ, He, Ho⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro %es' %d' %μ' %hs Hcr
  obtain ⟨rfl, rfl, hd⟩ := DevStep.top_iff.1 hs
  imod Hclose
  imodintro
  rw [List.append_nil]
  iframe Hμ He Ho
  iapply K $$ %d' %hd Hcr

/-- The pop arm emits the head of the queue, if any, and returns to the loop head; the byte joins
the bytes the era has emitted and the events so far.  The continuation learns that the events so
far parse as eras with era `g` open, and that the era's bytes are those emitted since the last
power event. -/
theorem wpDev_pop {q bs : List Nat} {es : List Event} :
    queueVar γs q ⊢@{IProp GF} outVar γs bs -∗ eventsVar es -∗
      ▷ (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ £ 1 -∗ queueVar γs q.tail -∗
        outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗ wpDev γs g .top) -∗
      wpDev γs g .pop := by
  iintro Hq Hb He K
  iapply wpDev_lift
  iintro %μ %es₀ %heras ⟨Hμ, He', Hb'⟩
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq'⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro %es' %d' %μ' %hs Hcr
  obtain ⟨rfl, hpop⟩ := DevStep.pop_iff.1 hs
  rcases hpop with ⟨b, q₀, hq₀, rfl, rfl⟩ | ⟨hq₀, rfl, rfl⟩
  · imod queueVar_update _ _ _ q₀ $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
    imod eventsVar_update _ _ (es₀ ++ [.byteOut b]) $$ He He' with ⟨%he, He, He'⟩
    imod outVar_update _ _ _ (openBytes (es₀ ++ [.byteOut b])) $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
    subst he hb
    obtain rfl : q = b :: q₀ := hq.trans hq₀
    imod Hclose
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq' He' Hb'
    simp only [popEvents, List.tail_cons, List.take_succ_cons, List.take_zero,
      openBytes_append_byteOut]
    iapply K $$ %⟨heras, trivial⟩ Hcr Hq Hb He
  · imod queueVar_update _ _ _ [] $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
    imod eventsVar_update _ _ es₀ $$ He He' with ⟨%he, He, He'⟩
    imod outVar_update _ _ _ (openBytes es₀) $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
    subst he hb
    obtain rfl : q = [] := hq.trans hq₀
    imod Hclose
    imodintro
    iunfold eraMirror
    simp only [popEvents, List.tail_nil, List.take_nil, List.append_nil, hq₀]
    iframe Hs Hr Hq' He' Hb'
    iapply K $$ %⟨heras, trivial⟩ Hcr Hq Hb He

end Lantana.ToyMach
