/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.BaseLemmas

/-! # ToyMach: the rules for single instructions

One rule per instruction of a hart, from `wpHart_lift`: `send`, `store`, `load`, `reserve`,
`release`, `jump`, `halt`; and one per program point of the device, from `wpDev_lift`: the loop
head and the pop arm.

Each rule that takes a fragment of the mirrors, and the load and the device's loop head, come in
two forms.  The form with the suffix `_acc` takes the fragment under an update that may open
invariants, `|={⊤,∅}=> ▷ ∃ …`, with the fragment and its existential under the later, so that an
invariant whose content is not timeless supplies it without a credit; after the step and with
`£ 1`, its continuation gets the fragment back and closes what it opened, `={∅,⊤}=∗`.  The form
without the suffix takes the fragment as an owned resource and a continuation under a later:
`wpHart_send`, `wpHart_store` (a blocked store retries in place, by Löb induction inside the
rule), `wpHart_load`, `wpHart_reserve`, `wpHart_release`, `wpDev_top`, `wpDev_pop`.  `wpHart_jump`
and `wpHart_halt` take no fragment.
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId}

/-! ## A hart -/

/-- `send b`, with the queue supplied under an update that may open invariants. -/
theorem wpHart_send_acc {b : Nat} {k : Prog} :
    (|={⊤,∅}=> ▷ ∃ q, queueVar γs q ∗
      (£ 1 -∗ queueVar γs (q ++ [b]) ={∅,⊤}=∗ wpHart γs g h k))
      ⊢@{IProp GF} wpHart γs g h (.send b k) := by
  iintro H
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq'⟩
  imod H with H
  imodintro
  inext
  icases H with ⟨%q, Hq, K⟩
  iintro %m' %μ' %hs Hcr
  obtain ⟨rfl, rfl⟩ := HartStep.send_iff.1 hs
  imod queueVar_update _ _ _ (q ++ [b]) $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
  subst hq
  imod K $$ Hcr Hq with Hw
  imodintro
  iunfold eraMirror
  iframe Hs Hr Hq' Hw

/-- `send b`: the byte joins the queue. -/
theorem wpHart_send {b : Nat} {k : Prog} {q : List Nat} :
    queueVar γs q ⊢@{IProp GF} ▷ (£ 1 -∗ queueVar γs (q ++ [b]) -∗ wpHart γs g h k) -∗
      wpHart γs g h (.send b k) := by
  iintro Hq K
  iapply wpHart_send_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iexists q
  iframe Hq
  iintro Hcr Hq
  imod Hclose
  imodintro
  iapply K $$ Hcr Hq

/-- `store v`, with the stores supplied under an update that may open invariants: the store
appends `v`, or, while the other hart holds the reservation, retries in place, and the
continuation of the retry proves the store again. -/
theorem wpHart_store_acc {v : Nat} {k : Prog} :
    (|={⊤,∅}=> ▷ ∃ l, storesHalf γs l ∗
      ((£ 1 -∗ storesHalf γs (l ++ [v]) ={∅,⊤}=∗ wpHart γs g h k) ∧
        (£ 1 -∗ storesHalf γs l ={∅,⊤}=∗ wpHart γs g h (.store v k))))
      ⊢@{IProp GF} wpHart γs g h (.store v k) := by
  iintro H
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  imod H with H
  imodintro
  inext
  icases H with ⟨%l, Hl, K⟩
  iintro %m' %μ' %hs Hcr
  rcases HartStep.store_iff.1 hs with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · icases K with ⟨K, -⟩
    imod storesHalf_update _ _ _ [v] $$ Hl Hs with ⟨%hl, Hl, Hs⟩
    subst hl
    imod K $$ Hcr Hl with Hw
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq Hw
  · icases K with ⟨-, K⟩
    imod K $$ Hcr Hl with Hw
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq Hw

/-- `store v`: the value joins the stores; while the other hart holds the reservation, the store
retries in place. -/
theorem wpHart_store {v : Nat} {k : Prog} {l : List Nat} :
    storesHalf γs l ⊢@{IProp GF} ▷ (£ 1 -∗ storesHalf γs (l ++ [v]) -∗ wpHart γs g h k) -∗
      wpHart γs g h (.store v k) := by
  iintro Hl K
  iloeb as IH
  iapply wpHart_store_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iexists l
  iframe Hl
  isplit
  · iintro Hcr Hl
    imod Hclose
    imodintro
    iapply K $$ Hcr Hl
  · iintro - Hl
    imod Hclose
    imodintro
    iapply IH $$ Hl
    inext
    iexact K

/-- `load`, with an update around the step that may open invariants: the hart reads the value
`v` of some store `t`, and gets a snapshot `l` of the stores that holds it. -/
theorem wpHart_load_acc {k : Nat → Prog} :
    (|={⊤,∅}=> ▷ ∀ (l : List Nat) (t v : Nat), ⌜l[t]? = some v⌝ -∗ storesSnap γs l -∗ £ 1
      ={∅,⊤}=∗ wpHart γs g h (k v))
      ⊢@{IProp GF} wpHart γs g h (.load k) := by
  iintro H
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  ihave #Hsn := storesHalf_snap $$ Hs
  imod H with H
  imodintro
  inext
  iintro %m' %μ' %hs Hcr
  obtain ⟨t, v, -, hv, rfl, rfl⟩ := HartStep.load_iff.1 hs
  imod H $$ %μ.stores %t %v %hv Hsn Hcr with Hw
  imodintro
  iunfold eraMirror
  iframe Hs Hr Hq Hw

/-- `load`: the hart reads the value `v` of some store `t`, and gets a snapshot `l` of the stores
that holds it. -/
theorem wpHart_load {k : Nat → Prog} :
    ▷ (∀ (l : List Nat) (t v : Nat), ⌜l[t]? = some v⌝ -∗ storesSnap γs l -∗ £ 1 -∗
        wpHart γs g h (k v))
      ⊢@{IProp GF} wpHart γs g h (.load k) := by
  iintro K
  iapply wpHart_load_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro %l %t %v %hv Hsn Hcr
  imod Hclose
  imodintro
  iapply K $$ %l %t %v %hv Hsn Hcr

/-- `reserve`, with the reservation supplied under an update that may open invariants. -/
theorem wpHart_reserve_acc {k : Prog} :
    (|={⊤,∅}=> ▷ ∃ r, resvVar γs r ∗
      (£ 1 -∗ resvVar γs (some h) ={∅,⊤}=∗ wpHart γs g h k))
      ⊢@{IProp GF} wpHart γs g h (.reserve k) := by
  iintro H
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr', Hq⟩
  imod H with H
  imodintro
  inext
  icases H with ⟨%r, Hr, K⟩
  iintro %m' %μ' %hs Hcr
  obtain ⟨rfl, rfl⟩ := HartStep.reserve_iff.1 hs
  imod resvVar_update _ _ _ (some h) $$ Hr Hr' with ⟨-, Hr, Hr'⟩
  imod K $$ Hcr Hr with Hw
  imodintro
  iunfold eraMirror
  iframe Hs Hr' Hq Hw

/-- `reserve`: the hart takes the reservation. -/
theorem wpHart_reserve {k : Prog} {r : Option HartId} :
    resvVar γs r ⊢@{IProp GF} ▷ (£ 1 -∗ resvVar γs (some h) -∗ wpHart γs g h k) -∗
      wpHart γs g h (.reserve k) := by
  iintro Hr K
  iapply wpHart_reserve_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iexists r
  iframe Hr
  iintro Hcr Hr
  imod Hclose
  imodintro
  iapply K $$ Hcr Hr

/-- `release`, with the reservation supplied under an update that may open invariants. -/
theorem wpHart_release_acc {k : Prog} :
    (|={⊤,∅}=> ▷ ∃ r, resvVar γs r ∗
      (£ 1 -∗ resvVar γs none ={∅,⊤}=∗ wpHart γs g h k))
      ⊢@{IProp GF} wpHart γs g h (.release k) := by
  iintro H
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr', Hq⟩
  imod H with H
  imodintro
  inext
  icases H with ⟨%r, Hr, K⟩
  iintro %m' %μ' %hs Hcr
  obtain ⟨rfl, rfl⟩ := HartStep.release_iff.1 hs
  imod resvVar_update _ _ _ none $$ Hr Hr' with ⟨-, Hr, Hr'⟩
  imod K $$ Hcr Hr with Hw
  imodintro
  iunfold eraMirror
  iframe Hs Hr' Hq Hw

/-- `release`: the hart gives the reservation back. -/
theorem wpHart_release {k : Prog} {r : Option HartId} :
    resvVar γs r ⊢@{IProp GF} ▷ (£ 1 -∗ resvVar γs none -∗ wpHart γs g h k) -∗
      wpHart γs g h (.release k) := by
  iintro Hr K
  iapply wpHart_release_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iexists r
  iframe Hr
  iintro Hcr Hr
  imod Hclose
  imodintro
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

/-- At its loop head the device stays or takes its pop arm, with an update around the step that
may open invariants. -/
theorem wpDev_top_acc :
    (|={⊤,∅}=> ▷ ∀ d, ⌜d = .top ∨ d = .pop⌝ -∗ £ 1 ={∅,⊤}=∗ wpDev γs g d)
      ⊢@{IProp GF} wpDev γs g .top := by
  iintro H
  iapply wpDev_lift
  iintro %μ %es %_ ⟨Hμ, He, Ho⟩
  imod H with H
  imodintro
  inext
  iintro %es' %d' %μ' %hs Hcr
  obtain ⟨rfl, rfl, hd⟩ := DevStep.top_iff.1 hs
  imod H $$ %d' %hd Hcr with Hw
  imodintro
  rw [List.append_nil]
  iframe Hμ He Ho Hw

/-- At its loop head the device stays or takes its pop arm. -/
theorem wpDev_top :
    ▷ (∀ d, ⌜d = .top ∨ d = .pop⌝ -∗ £ 1 -∗ wpDev γs g d) ⊢@{IProp GF} wpDev γs g .top := by
  iintro K
  iapply wpDev_top_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro %d %hd Hcr
  imod Hclose
  imodintro
  iapply K $$ %d %hd Hcr

/-- The pop arm, with the queue, the era's bytes and the events supplied under an update that may
open invariants: it emits the head of the queue, if any, and returns to the loop head; the byte
joins the era's bytes and the events so far.  The continuation learns that the events so far
parse as eras with era `g` open, and that the era's bytes are those emitted since the last power
event. -/
theorem wpDev_pop_acc :
    (|={⊤,∅}=> ▷ ∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
      (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ £ 1 -∗ queueVar γs q.tail -∗
        outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) ={∅,⊤}=∗ wpDev γs g .top))
      ⊢@{IProp GF} wpDev γs g .pop := by
  iintro H
  iapply wpDev_lift
  iintro %μ %es₀ %heras ⟨Hμ, He', Hb'⟩
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq'⟩
  imod H with H
  imodintro
  inext
  icases H with ⟨%q, %bs, %es, Hq, Hb, He, K⟩
  iintro %es' %d' %μ' %hs Hcr
  obtain ⟨rfl, hpop⟩ := DevStep.pop_iff.1 hs
  rcases hpop with ⟨b, q₀, hq₀, rfl, rfl⟩ | ⟨hq₀, rfl, rfl⟩
  · imod queueVar_update _ _ _ q₀ $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
    imod eventsVar_update _ _ (es₀ ++ [.byteOut b]) $$ He He' with ⟨%he, He, He'⟩
    imod outVar_update _ _ _ (openBytes (es₀ ++ [.byteOut b])) $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
    subst he hb
    obtain rfl : q = b :: q₀ := hq.trans hq₀
    simp only [popEvents, List.tail_cons, List.take_succ_cons, List.take_zero,
      openBytes_append_byteOut]
    imod K $$ %⟨heras, trivial⟩ Hcr Hq Hb He with Hw
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq' He' Hb' Hw
  · imod queueVar_update _ _ _ [] $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
    imod eventsVar_update _ _ es₀ $$ He He' with ⟨%he, He, He'⟩
    imod outVar_update _ _ _ (openBytes es₀) $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
    subst he hb
    obtain rfl : q = [] := hq.trans hq₀
    simp only [popEvents, List.tail_nil, List.take_nil, List.append_nil]
    imod K $$ %⟨heras, trivial⟩ Hcr Hq Hb He with Hw
    imodintro
    iunfold eraMirror
    rw [hq₀]
    iframe Hs Hr Hq' He' Hb' Hw

/-- The pop arm emits the head of the queue, if any, and returns to the loop head; the byte joins
the era's bytes and the events so far.  The continuation learns that the events so far parse as
eras with era `g` open, and that the era's bytes are those emitted since the last power
event. -/
theorem wpDev_pop {q bs : List Nat} {es : List Event} :
    queueVar γs q ⊢@{IProp GF} outVar γs bs -∗ eventsVar es -∗
      ▷ (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ £ 1 -∗ queueVar γs q.tail -∗
        outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗ wpDev γs g .top) -∗
      wpDev γs g .pop := by
  iintro Hq Hb He K
  iapply wpDev_pop_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iexists q, bs, es
  iframe Hq Hb He
  iintro %hf Hcr Hq Hb He
  imod Hclose
  imodintro
  iapply K $$ %hf Hcr Hq Hb He

end Lantana.ToyMach
