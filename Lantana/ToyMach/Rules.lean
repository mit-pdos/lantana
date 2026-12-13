/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.BaseLemmas

/-! # ToyMach: the rules for single instructions

One rule per instruction of a hart (`wpHart_send`, `wpHart_store`, `wpHart_load`,
`wpHart_reserve`, `wpHart_release`, `wpHart_jump`, `wpHart_halt`) and one per program point of
the device (`wpDev_top`, `wpDev_pop`), each at the coinduction hypotheses `⟨rh, gh⟩` with its
continuation at `⟨gh, gh⟩`.  A rule that takes a fragment of the mirrors has a second form with
the suffix `_acc`, which takes the fragment under an update that may open invariants.
See `docs/toymach.md`, §3.3. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
  [DecGS PROP K] [ModelGS_gen Idx GS]
  [TemporalGS_gen Expr State Event Lv GS] [ToyGS_gen GS]
  [TemporalInterp_gen Expr State Event PROP] {rh gh : lwp.Hyp_gen Expr Val PROP}

variable {γs : EraNames} {g : Nat} {h : HartId}

/-! ## A hart -/

/-- `send b`, with the queue supplied under an update that may open invariants. -/
theorem wpHart_send_acc {b : Nat} {k : Prog} :
    (|={⊤,∅}=> ∃ q, queueVar γs q ∗
      (queueVar γs (q ++ [b]) ={∅,⊤}=∗ wpHart γs g h k gh gh))
      ⊢@{PROP} wpHart γs g h (.send b k) rh gh := by
  iintro H
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq'⟩
  imod H with ⟨%q, Hq, K⟩
  imodintro
  iintro %m' %μ' %hs
  obtain ⟨rfl, rfl⟩ := HartStep.send_iff.1 hs
  imod queueVar_update _ _ _ (q ++ [b]) $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
  subst hq
  imod K $$ Hq with Hw
  imodintro
  iunfold eraMirror
  iframe Hs Hr Hq' Hw

/-- `send b`: the byte joins the queue. -/
theorem wpHart_send {b : Nat} {k : Prog} {q : List Nat} :
    queueVar γs q ⊢@{PROP} (queueVar γs (q ++ [b]) -∗ wpHart γs g h k gh gh) -∗
      wpHart γs g h (.send b k) rh gh := by
  iintro Hq K
  iapply wpHart_send_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists q
  iframe Hq
  iintro Hq
  imod Hclose
  imodintro
  iapply K $$ Hq

/-- `store v`, with the stores supplied under an update that may open invariants: the store
appends `v`, or, while the other hart holds the reservation, retries in place, and the
continuation of the retry proves the store again. -/
theorem wpHart_store_acc {v : Nat} {k : Prog} :
    (|={⊤,∅}=> ∃ l, storesHalf γs l ∗
      ((storesHalf γs (l ++ [v]) ={∅,⊤}=∗ wpHart γs g h k gh gh) ∧
        (storesHalf γs l ={∅,⊤}=∗ wpHart γs g h (.store v k) gh gh)))
      ⊢@{PROP} wpHart γs g h (.store v k) rh gh := by
  iintro H
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  imod H with ⟨%l, Hl, K⟩
  imodintro
  iintro %m' %μ' %hs
  rcases HartStep.store_iff.1 hs with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · icases K with ⟨K, -⟩
    imod storesHalf_update _ _ _ [v] $$ Hl Hs with ⟨%hl, Hl, Hs⟩
    subst hl
    imod K $$ Hl with Hw
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq Hw
  · icases K with ⟨-, K⟩
    imod K $$ Hl with Hw
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq Hw

/-- `store v`: the value joins the stores; while the other hart holds the reservation, the store
retries in place. -/
theorem wpHart_store {v : Nat} {k : Prog} {l : List Nat} :
    storesHalf γs l ⊢@{PROP} (storesHalf γs (l ++ [v]) -∗ wpHart γs g h k gh gh) -∗
      wpHart γs g h (.store v k) rh gh := by
  iintro Hl K
  iapply (wpHart_coind (rh := rh) (gh := gh) (m := fun _ : Unit => .store v k)
    (I := fun _ => iprop(storesHalf γs l ∗
      (storesHalf γs (l ++ [v]) -∗ wpHart γs g h k gh gh)))) $$ [] %() [Hl K]
  · iintro !> %gh' %hg #IH %_ ⟨Hl, K⟩
    iapply wpHart_store_acc
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    iexists l
    iframe Hl
    isplit
    · iintro Hl
      imod Hclose
      imodintro
      iapply wpHart_hyp_mono hg hg
      iapply K $$ Hl
    · iintro Hl
      imod Hclose
      imodintro
      iapply IH $$ %()
      iframe Hl K
  · iframe Hl K

/-- `load`, with an update around the step that may open invariants: the hart reads the value
`v` of some store `t`, and gets a snapshot `l` of the stores that holds it. -/
theorem wpHart_load_acc {k : Nat → Prog} :
    (|={⊤,∅}=> ∀ (l : List Nat) (t v : Nat), ⌜l[t]? = some v⌝ -∗ storesSnap γs l
      ={∅,⊤}=∗ wpHart γs g h (k v) gh gh)
      ⊢@{PROP} wpHart γs g h (.load k) rh gh := by
  iintro H
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  ihave #Hsn := storesHalf_snap $$ Hs
  imod H with H
  imodintro
  iintro %m' %μ' %hs
  obtain ⟨t, v, -, hv, rfl, rfl⟩ := HartStep.load_iff.1 hs
  imod H $$ %μ.stores %t %v %hv Hsn with Hw
  imodintro
  iunfold eraMirror
  iframe Hs Hr Hq Hw

/-- `load`: the hart reads the value `v` of some store `t`, and gets a snapshot `l` of the stores
that holds it. -/
theorem wpHart_load {k : Nat → Prog} :
    (∀ (l : List Nat) (t v : Nat), ⌜l[t]? = some v⌝ -∗ storesSnap γs l -∗
        wpHart γs g h (k v) gh gh)
      ⊢@{PROP} wpHart γs g h (.load k) rh gh := by
  iintro K
  iapply wpHart_load_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose %l %t %v %hv Hsn
  imod Hclose
  imodintro
  iapply K $$ %l %t %v %hv Hsn

/-- `reserve`, with the reservation supplied under an update that may open invariants. -/
theorem wpHart_reserve_acc {k : Prog} :
    (|={⊤,∅}=> ∃ r, resvVar γs r ∗
      (resvVar γs (some h) ={∅,⊤}=∗ wpHart γs g h k gh gh))
      ⊢@{PROP} wpHart γs g h (.reserve k) rh gh := by
  iintro H
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr', Hq⟩
  imod H with ⟨%r, Hr, K⟩
  imodintro
  iintro %m' %μ' %hs
  obtain ⟨rfl, rfl⟩ := HartStep.reserve_iff.1 hs
  imod resvVar_update _ _ _ (some h) $$ Hr Hr' with ⟨-, Hr, Hr'⟩
  imod K $$ Hr with Hw
  imodintro
  iunfold eraMirror
  iframe Hs Hr' Hq Hw

/-- `reserve`: the hart takes the reservation. -/
theorem wpHart_reserve {k : Prog} {r : Option HartId} :
    resvVar γs r ⊢@{PROP} (resvVar γs (some h) -∗ wpHart γs g h k gh gh) -∗
      wpHart γs g h (.reserve k) rh gh := by
  iintro Hr K
  iapply wpHart_reserve_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists r
  iframe Hr
  iintro Hr
  imod Hclose
  imodintro
  iapply K $$ Hr

/-- `release`, with the reservation supplied under an update that may open invariants. -/
theorem wpHart_release_acc {k : Prog} :
    (|={⊤,∅}=> ∃ r, resvVar γs r ∗
      (resvVar γs none ={∅,⊤}=∗ wpHart γs g h k gh gh))
      ⊢@{PROP} wpHart γs g h (.release k) rh gh := by
  iintro H
  iapply wpHart_lift
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr', Hq⟩
  imod H with ⟨%r, Hr, K⟩
  imodintro
  iintro %m' %μ' %hs
  obtain ⟨rfl, rfl⟩ := HartStep.release_iff.1 hs
  imod resvVar_update _ _ _ none $$ Hr Hr' with ⟨-, Hr, Hr'⟩
  imod K $$ Hr with Hw
  imodintro
  iunfold eraMirror
  iframe Hs Hr' Hq Hw

/-- `release`: the hart gives the reservation back. -/
theorem wpHart_release {k : Prog} {r : Option HartId} :
    resvVar γs r ⊢@{PROP} (resvVar γs none -∗ wpHart γs g h k gh gh) -∗
      wpHart γs g h (.release k) rh gh := by
  iintro Hr K
  iapply wpHart_release_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists r
  iframe Hr
  iintro Hr
  imod Hclose
  imodintro
  iapply K $$ Hr

/-- `jump l`: the hart continues with the code at `l`. -/
theorem wpHart_jump {l : Label} :
    wpHart γs g h (code l) gh gh ⊢@{PROP} wpHart γs g h (.jump l) rh gh := by
  iintro K
  iapply wpHart_lift
  iintro %μ Hμ
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose %m' %μ' %hs
  obtain ⟨rfl, rfl⟩ := HartStep.jump_iff.1 hs
  imod Hclose
  imodintro
  iframe Hμ K

/-- `halt`: the hart loops in place for ever. -/
theorem wpHart_halt : ⊢@{PROP} wpHart γs g h .halt rh gh := by
  iapply (wpHart_coind (rh := rh) (gh := gh) (m := fun _ : Unit => .halt)
    (I := fun _ => iprop(emp))) $$ [] %() []
  · iintro !> %gh' %_ #IH %_ -
    iapply wpHart_lift
    iintro %μ Hμ
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose %m' %μ' %hs
    obtain ⟨rfl, rfl⟩ := HartStep.halt_iff.1 hs
    imod Hclose
    imodintro
    iframe Hμ
    iapply IH $$ %()
    iempintro
  · iempintro

/-! ## The device -/

/-- The events of a pop of the queue `q`: its head, if any, emitted. -/
def popEvents : List Nat → List Event
  | [] => []
  | b :: _ => [.byteOut b]

/-- At its loop head the device stays or takes its pop arm, with an update around the step that
may open invariants. -/
theorem wpDev_top_acc :
    (|={⊤,∅}=> ∀ d, ⌜d = .top ∨ d = .pop⌝ ={∅,⊤}=∗ wpDev γs g d gh gh)
      ⊢@{PROP} wpDev γs g .top rh gh := by
  iintro H
  iapply wpDev_lift
  iintro %μ %es %_ ⟨Hμ, He, Ho⟩
  imod H with H
  imodintro
  iintro %es' %d' %μ' %hs
  obtain ⟨rfl, rfl, hd⟩ := DevStep.top_iff.1 hs
  imod H $$ %d' %hd with Hw
  imodintro
  rw [List.append_nil]
  iframe Hμ He Ho Hw

/-- At its loop head the device stays or takes its pop arm. -/
theorem wpDev_top :
    (∀ d, ⌜d = .top ∨ d = .pop⌝ -∗ wpDev γs g d gh gh) ⊢@{PROP} wpDev γs g .top rh gh := by
  iintro K
  iapply wpDev_top_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose %d %hd
  imod Hclose
  imodintro
  iapply K $$ %d %hd

/-- The pop arm, with the queue, the era's bytes and the events supplied under an update that may
open invariants: it emits the head of the queue, if any, which joins the era's bytes and the
events so far, and returns to the loop head. -/
theorem wpDev_pop_acc :
    (|={⊤,∅}=> ∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
      (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ queueVar γs q.tail -∗
        outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) ={∅,⊤}=∗
          wpDev γs g .top gh gh))
      ⊢@{PROP} wpDev γs g .pop rh gh := by
  iintro H
  iapply wpDev_lift
  iintro %μ %es₀ %heras ⟨Hμ, He', Hb'⟩
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq'⟩
  imod H with ⟨%q, %bs, %es, Hq, Hb, He, K⟩
  imodintro
  iintro %es' %d' %μ' %hs
  obtain ⟨rfl, hpop⟩ := DevStep.pop_iff.1 hs
  rcases hpop with ⟨b, q₀, hq₀, rfl, rfl⟩ | ⟨hq₀, rfl, rfl⟩
  · imod queueVar_update _ _ _ q₀ $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
    imod eventsVar_update _ _ (es₀ ++ [.byteOut b]) $$ He He' with ⟨%he, He, He'⟩
    imod outVar_update _ _ _ [b] $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
    subst he hb
    obtain rfl : q = b :: q₀ := hq.trans hq₀
    simp only [popEvents, List.tail_cons, List.take_succ_cons, List.take_zero,
      openBytes_append_byteOut]
    imod K $$ %⟨heras, trivial⟩ Hq Hb He with Hw
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq' He' Hb' Hw
  · imod queueVar_update _ _ _ [] $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
    imod eventsVar_update _ _ es₀ $$ He He' with ⟨%he, He, He'⟩
    imod outVar_update _ _ _ [] $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
    subst he hb
    obtain rfl : q = [] := hq.trans hq₀
    simp only [popEvents, List.tail_nil, List.take_nil, List.append_nil]
    imod K $$ %⟨heras, trivial⟩ Hq Hb He with Hw
    imodintro
    iunfold eraMirror
    rw [hq₀]
    iframe Hs Hr Hq' He' Hb' Hw

/-- The pop arm emits the head of the queue, if any, and returns to the loop head; the byte joins
the era's bytes and the events so far.  The continuation learns that the events so far parse as
eras with era `g` open, and that the era's bytes are those emitted since the last power
event. -/
theorem wpDev_pop {q bs : List Nat} {es : List Event} :
    queueVar γs q ⊢@{PROP} outVar γs bs -∗ eventsVar es -∗
      (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ queueVar γs q.tail -∗
        outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗ wpDev γs g .top gh gh) -∗
      wpDev γs g .pop rh gh := by
  iintro Hq Hb He K
  iapply wpDev_pop_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists q, bs, es
  iframe Hq Hb He
  iintro %hf Hq Hb He
  imod Hclose
  imodintro
  iapply K $$ %hf Hq Hb He

end Lantana.ToyMach
