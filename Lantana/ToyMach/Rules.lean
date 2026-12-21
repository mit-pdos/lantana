/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.RulesAt

/-! # ToyMach: the rules for single instructions

One rule per instruction of a hart and one per program point of the device, on the weakest
preconditions at every thread id and counts (`wpHart`, `wpDev`), each at the coinduction
hypotheses `rh gh` with its continuation at `gh gh`: the rules at exact counts of
`Lantana.ToyMach.RulesAt` at the empty bill. A rule with the suffix `_acc` takes its premise under
a masked update that may open invariants, so that a fragment of the mirrors can come out of an
invariant; the form without the suffix takes it as it is.
See `docs/toymach.md`, §3.3.

## Main statements
`wpHart_send`, `wpHart_store`, `wpHart_load`, `wpHart_reserve`, `wpHart_release`, `wpHart_jump`,
`wpHart_halt`, `wpDev_top`, `wpDev_pop` and the forms `_acc` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  [ToyIn B] [TraceIn Expr State Event B] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {rh gh : LConf B GF Expr Val → iProp B GF}

variable {γs : EraNames} {g : Nat} {h : HartId}

/-! ## A hart -/

/-- `send b`, its premise under a masked update. -/
theorem wpHart_send_acc {b : Nat} {k : Prog} :
    fupd β d ⊤ ∅ iprop(∃ q, queueVar γs q ∗
      (queueVar γs (q ++ [b]) -∗ fupd β d ∅ ⊤ (wpHart β d J γs g h k gh gh)))
      ⊢ wpHart β d J γs g h (.send b k) rh gh := by
  iintro H %i %c
  iapply wpHartAt_send_acc
  imod H with ⟨%q, Hq, K⟩
  imodintro
  iexists q
  iframe Hq
  iintro Hq
  imod K $$ Hq with K
  imodintro
  iapply wpThreadAt_of_wpThread $$ K

/-- `send b`: the byte joins the queue. -/
theorem wpHart_send {b : Nat} {k : Prog} {q : List Nat} :
    queueVar γs q ⊢ (queueVar γs (q ++ [b]) -∗ wpHart β d J γs g h k gh gh) -∗
      wpHart β d J γs g h (.send b k) rh gh := by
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

/-- `store v`, its premise under a masked update: the continuation of a retry proves the store
again. -/
theorem wpHart_store_acc {v : Nat} {k : Prog} :
    fupd β d ⊤ ∅ iprop(∃ l, storesHalf γs l ∗
      ((storesHalf γs (l ++ [v]) -∗ fupd β d ∅ ⊤ (wpHart β d J γs g h k gh gh)) ∧
        (storesHalf γs l -∗ fupd β d ∅ ⊤ (wpHart β d J γs g h (.store v k) gh gh))))
      ⊢ wpHart β d J γs g h (.store v k) rh gh := by
  iintro H %i %c
  iapply wpHartAt_store_acc
  imod H with ⟨%l, Hl, K⟩
  imodintro
  iexists l
  iframe Hl
  isplit
  · icases K with ⟨K, -⟩
    iintro Hl
    imod K $$ Hl with K
    imodintro
    iapply wpThreadAt_of_wpThread $$ K
  · icases K with ⟨-, K⟩
    iintro Hl
    imod K $$ Hl with K
    imodintro
    iapply wpThreadAt_of_wpThread $$ K

/-- `store v`: the value joins the stores, or, while the other hart holds the reservation, the
store retries in place. -/
theorem wpHart_store {v : Nat} {k : Prog} {l : List Nat} :
    storesHalf γs l ⊢ (storesHalf γs (l ++ [v]) -∗ wpHart β d J γs g h k gh gh) -∗
      wpHart β d J γs g h (.store v k) rh gh := by
  iintro Hl K
  iapply (wpHart_coind (rh := rh) (gh := gh) (m := fun _ : Unit => .store v k)
    (I := fun _ => iprop(storesHalf γs l ∗
      (storesHalf γs (l ++ [v]) -∗ wpHart β d J γs g h k gh gh)))) $$ [] %() [Hl K]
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
      iapply wpThread_hyp_mono hg hg
      iapply K $$ Hl
    · iintro Hl
      imod Hclose
      imodintro
      iapply IH $$ %()
      iframe Hl K
  · iframe Hl K

/-- `load`, its premise under a masked update. -/
theorem wpHart_load_acc {k : Nat → Prog} :
    fupd β d ⊤ ∅ iprop(∀ (l : List Nat) (t v : Nat), ⌜l[t]? = some v⌝ -∗ storesSnap γs l -∗
      fupd β d ∅ ⊤ (wpHart β d J γs g h (k v) gh gh))
      ⊢ wpHart β d J γs g h (.load k) rh gh := by
  iintro H %i %c
  iapply wpHartAt_load_obl_acc (R := ∅) $$ []
  · iapply Wit.layers_empty
  imod H with H
  imodintro
  iintro %l %t %v %hv Hsn -
  imod H $$ %l %t %v %hv Hsn with K
  imodintro
  iapply wpThreadAt_of_wpThread $$ K

/-- `load`: the hart reads the value `v` of some store `t`, and gets a snapshot `l` of the stores
that holds it. -/
theorem wpHart_load {k : Nat → Prog} :
    (∀ (l : List Nat) (t v : Nat), ⌜l[t]? = some v⌝ -∗ storesSnap γs l -∗
        wpHart β d J γs g h (k v) gh gh)
      ⊢ wpHart β d J γs g h (.load k) rh gh := by
  iintro K
  iapply wpHart_load_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose %l %t %v %hv Hsn
  imod Hclose
  imodintro
  iapply K $$ %l %t %v %hv Hsn

/-- `reserve`, its premise under a masked update. -/
theorem wpHart_reserve_acc {k : Prog} :
    fupd β d ⊤ ∅ iprop(∃ r, resvVar γs r ∗
      (resvVar γs (some h) -∗ fupd β d ∅ ⊤ (wpHart β d J γs g h k gh gh)))
      ⊢ wpHart β d J γs g h (.reserve k) rh gh := by
  iintro H %i %c
  iapply wpHartAt_reserve_acc
  imod H with ⟨%r, Hr, K⟩
  imodintro
  iexists r
  iframe Hr
  iintro Hr
  imod K $$ Hr with K
  imodintro
  iapply wpThreadAt_of_wpThread $$ K

/-- `reserve`: the hart takes the reservation. -/
theorem wpHart_reserve {k : Prog} {r : Option HartId} :
    resvVar γs r ⊢ (resvVar γs (some h) -∗ wpHart β d J γs g h k gh gh) -∗
      wpHart β d J γs g h (.reserve k) rh gh := by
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

/-- `release`, its premise under a masked update. -/
theorem wpHart_release_acc {k : Prog} :
    fupd β d ⊤ ∅ iprop(∃ r, resvVar γs r ∗
      (resvVar γs none -∗ fupd β d ∅ ⊤ (wpHart β d J γs g h k gh gh)))
      ⊢ wpHart β d J γs g h (.release k) rh gh := by
  iintro H %i %c
  iapply wpHartAt_release_acc
  imod H with ⟨%r, Hr, K⟩
  imodintro
  iexists r
  iframe Hr
  iintro Hr
  imod K $$ Hr with K
  imodintro
  iapply wpThreadAt_of_wpThread $$ K

/-- `release`: the hart gives the reservation back. -/
theorem wpHart_release {k : Prog} {r : Option HartId} :
    resvVar γs r ⊢ (resvVar γs none -∗ wpHart β d J γs g h k gh gh) -∗
      wpHart β d J γs g h (.release k) rh gh := by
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
    wpHart β d J γs g h (code l) gh gh ⊢ wpHart β d J γs g h (.jump l) rh gh := by
  iintro K %i %c
  iapply wpHartAt_jump $$ [] [K]
  · iapply Obl.fuels_empty
  · iapply wpThreadAt_of_wpThread $$ K

/-- `halt`: the hart loops in place for ever. -/
theorem wpHart_halt : ⊢ wpHart β d J γs g h .halt rh gh := by
  iintro %i %c
  iapply wpHartAt_halt

/-! ## The device -/

/-- The device's loop head, its premise under a masked update. -/
theorem wpDev_top_acc :
    fupd β d ⊤ ∅ iprop(∀ m, ⌜m = .top ∨ m = .pop⌝ -∗ fupd β d ∅ ⊤ (wpDev β d J γs g m gh gh))
      ⊢ wpDev β d J γs g .top rh gh := by
  iintro H
  iapply wpDev_lift
  iintro %μ %es %_ ⟨Hμ, He, Ho⟩
  imod H with H
  imodintro
  iintro %es' %m' %μ' %hs
  obtain ⟨rfl, rfl, hm⟩ := DevStep.top_iff.1 hs
  imod H $$ %m' %hm with Hw
  imodintro
  rw [List.append_nil]
  iframe Hμ He Ho Hw

/-- At its loop head the device stays or takes its pop arm. -/
theorem wpDev_top :
    (∀ m, ⌜m = .top ∨ m = .pop⌝ -∗ wpDev β d J γs g m gh gh) ⊢ wpDev β d J γs g .top rh gh := by
  iintro K
  iapply wpDev_top_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose %m %hm
  imod Hclose
  imodintro
  iapply K $$ %m %hm

/-- The device's pop arm, its premise under a masked update. -/
theorem wpDev_pop_acc :
    fupd β d ⊤ ∅ iprop(∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
      (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ queueVar γs q.tail -∗
        outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗
          fupd β d ∅ ⊤ (wpDev β d J γs g .top gh gh)))
      ⊢ wpDev β d J γs g .pop rh gh := by
  iintro H %i %c
  iapply wpDevAt_pop_acc $$ []
  · iapply Obl.fuels_empty
  imod H with ⟨%q, %bs, %es, Hq, Hb, He, K⟩
  imodintro
  iexists q, bs, es
  iframe Hq Hb He
  iintro %hf Hq Hb He
  imod K $$ %hf Hq Hb He with K
  imodintro
  iapply wpThreadAt_of_wpThread $$ K

/-- The pop arm emits the head of the queue, if any, and returns to the loop head; the continuation
learns that the events so far parse as eras with the era open. -/
theorem wpDev_pop {q bs : List Nat} {es : List Event} :
    queueVar γs q ⊢ outVar γs bs -∗ eventsVar es -∗
      (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ queueVar γs q.tail -∗
        outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗
          wpDev β d J γs g .top gh gh) -∗
      wpDev β d J γs g .pop rh gh := by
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
