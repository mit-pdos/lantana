/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.System.EraRegistry
public import Lantana.ToyMach.System.Device

/-! # ToyMach with units: the device with its standing promise

The device of `Lantana.ToyMach.System.Device` with `Budget.unit` in place of the reserve, the
package and the large units.  `dev_top_wit` is the wait at the loop head, paid by `.wait .large`.
`dev_round` pays a round from the promise's unit of the depth `deviceDepth`, the call of the wait
and the `.large` of the pop; `dev_loop` is the loop of `ToyMach.dev_loop_of_round` with these
rounds, and `dev_spec_era` starts it from the fork.
See `docs/budget.md`, §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode Iris.Std
open NoStepIndex (Rank)
open scoped Lantana.Measure

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [ToyGS GF] {rh gh : lwp.Hyp Expr Val GF}

/-- The depth of the device's wait at its loop head: it calls nothing. -/
abbrev topDepth : Depth := Depth.above []

/-- The depth of one round of the device: the wait at the loop head. -/
abbrev deviceDepth : Depth := Depth.above [topDepth]

section Rules

variable [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat} {B : OblIds} {L : Layer}

/-- The device at its loop head, with a fairness witness `kw` of `arm i` at its count `e` and a
unit of `topDepth`, reaches its pop arm. -/
theorem dev_top_wit {kw : FairWitId} {e : Nat} (α : Fuel) (he : c (.arm i) = e) :
    (∀ c', wpDevAt γs g i c' B .pop gh gh) ⊢@{IProp GF} Fair.wit kw (.arm i) e -∗
      Fair.fuels kw α ∅ -∗ Budget.unit B L topDepth -∗ wpDevAt γs g i c B .top rh gh := by
  iintro Hd #Hw Hfu HU
  iapply wpThreadAt_fupd
  imod Budget.pay (.wait .large) trivial $$ HU with HP
  imod Budget.paid_fair_ind kw α
    iprop(∀ rh' : lwp.Hyp Expr Val GF, (∀ c', wpDevAt γs g i c' B .pop gh gh) -∗
      wpDevAt γs g i c B .top rh' gh) $$ HP Hfu [] with HQ
  · imodintro
    iintro IH
    imodintro
    iintro HP %rh' Hd
    iapply Budgeted.wpDevAt_top_wit_acc he $$ Hw HP
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    isplit
    · imod Hclose
      imodintro
      iapply Hd
    · iintro Hcr
      imod Hclose
      imod IH $$ Hcr with HQ
      imodintro
      iapply HQ $$ %gh Hd
  imodintro
  iapply HQ $$ %rh Hd

/-- One round of the device that owes `k`, from the fuel of its promise at the unit of
`deviceDepth`: the unit pays the wait at the loop head (`dev_top_wit`) and a large unit for the
pop. -/
theorem dev_round (k : OblId) :
    (∀ c', Obl.fuels {k} ℵ -∗ wpDevAt γs g i c' {k} .pop gh gh) ⊢@{IProp GF}
      Obl.fuel k 0 deviceDepth.unit -∗ wpDevAt γs g i c {k} .top rh gh := by
  iintro Hd Hf
  ihave HU := (Budget.unit_singleton k deviceDepth).2 $$ Hf
  iapply wpThreadAt_fupd
  imod Budget.pay (.seq (.call topDepth) .large) ⟨by depth_lt, trivial⟩ $$ HU with HU
  icases (Budget.paid_seq _ _).1 $$ HU with ⟨HU, Hl⟩
  ihave HU := (Budget.paid_call _).1 $$ HU
  imodintro
  iapply wpDevAt_wit_alloc (i := i) (f := .arm i) rfl
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply dev_top_wit α rfl $$ [Hd Hl] Hw Hfu HU
  iintro %c'
  iapply Hd $$ %c' [Hl]
  iapply Budget.paid_large $$ Hl

end Rules

/-- **The device's loop** of `ToyMach.dev_loop_of_round` with the unit of `deviceDepth`: each round
pays from the promise's unit the wait at the loop head and the pop (`dev_round`). -/
theorem dev_loop (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (i : ThreadId) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} sendInv g γs γ -∗ toyAlways -∗
      eraName g γs -∗
      ∀ c m bs₀ k, outSnap γs bs₀ -∗ ⌜m ≤ bs₀.length⌝ -∗
        eraPromise γr g i k (.devPops m) deviceDepth -∗ wpDevAt γs g i c {k} .top rh gh := by
  iintro #Hr #Hs #Ht #Hn %c %m %bs₀ %k Hsn Hm Hp
  iapply ToyMach.dev_loop_of_round g γs γ γr i deviceDepth.unit (fun _ _ _ k => dev_round k)
    $$ Hr Hs Ht Hn %c %m %bs₀ %k Hsn Hm [Hp]
  iapply (eraPromise_iff γr g i k _ deviceDepth).1 $$ Hp

/-- **The device** at its thread `3 * g + 3`, from the fork, at the counts zero and with its
promise `k`, `devPops 0`, in its bill: it runs its loop from a snapshot of no byte
(`dev_loop`). -/
theorem dev_spec_era (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (k : OblId) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} sendInv g γs γ -∗ toyAlways -∗
      eraPromise γr g (3 * g + 3) k (.devPops 0) deviceDepth -∗
      wpDevAt γs g (3 * g + 3) (fun _ => 0) {k} .top rh gh := by
  iintro #Hr #Hs #Ht Hp
  iapply wpThreadAt_eraName
  iintro #Hera
  iapply wpThreadAt_fupd
  imod MonoList.lb_own_nil (α := Nat) γs.out with #Hsn
  imodintro
  iapply dev_loop g γs γ γr (3 * g + 3) $$ Hr Hs Ht Hera %(fun _ => 0) %0 %([] : List Nat) %k
    [Hsn] [] Hp
  · iunfold outSnap
    iexact Hsn
  · ipureintro
    exact Nat.le_refl 0

end Lantana.ToyMach.Budgeted
