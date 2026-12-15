/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.TicketLock2
public import Lantana.ProgramLogic.Ranks.AtWorld

/-! # The starvation-free ticket lock as a library of operations, with units

The three functions of `Lantana.HeapLang.Examples.TicketLock2` as call specifications given by
triples (`Lantana/ProgramLogic/CallSpec.lean`): `initSpec`, `acquireSpec`, `releaseSpec` have the
pre- and postconditions of the specifications of `TicketLock2.Budgeted`, with a unit of the lock's
depth in fuel of the caller's layer, called at `⊤`. `lockSpec` is their union.

* `init_specX`, `acquire_specX`, `release_specX`: the lock's triples at `lWP[J]⟨r, g⟩`, for every
  `J` that contains the operation (`lwp.CallSpec.lwp_call_triples`), which a client calls as it
  would call the lock's specifications.
* `lockSpec_close`: the lock's functions close its specification
  (`lwp.CallSpec.lwp_close_triples`): client code against `lockSpec ∪ J` is client code against
  `J`.

The clients are in `TicketLock2IfaceClient.lean` and `TicketLock2IfaceContended.lean`. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2Iface.Budgeted

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock2 (init acquire release TicketLock2G TicketLockName
  isFairLock lockToken ownFairLockLevel)
open Lantana.HeapLang.Examples.TicketLock2.Budgeted (initDepth acquireDepth releaseDepth)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

section Iface
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock2G GF] [FairChoices Idx]

/-! ## The operations -/

/-- `init #()` with a unit of `initDepth` in fuel of the layer `L`; the caller chooses the level
`ℓ` of the new lock. -/
abbrev initSpec : lwp.CallSpec Exp Val GF :=
  .triples (A := Layer × Layer × OblIds × List ECtxItem)
    (fun _ (L, _, G, C) i =>
      iprop(threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗ Budget.unit G L initDepth))
    (fun _ => hl(v(&init) #())) (fun _ => ⊤)
    (fun (_, ℓ, G, C) i tl => iprop(∃ γ : TicketLockName, threadExpr i C hl(v(&tl)) ∗
      thCarriers i G ∗ ownFairLockLevel γ ℓ (.own 1) ∗
      (∀ (E : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
        R -∗ |={E}=>m isFairLock tl γ R)))

/-- `acquire tl` with a unit of `acquireDepth` in fuel of a layer `L` at or above `ℓ + ω`, for
the lock of the level `ℓ`; afterwards the unlock obligation `κu`, with one unit of fuel at
`ℓ`. -/
abbrev acquireSpec : lwp.CallSpec Exp Val GF :=
  .triples (A := Layer × OblIds × Val × TicketLockName × DFrac × Layer ×
      ((R : IProp GF) × (r : GF.I) ×' HasRank R r) × List ECtxItem)
    (fun _ (L, G, tl, γ, dq, ℓ, ⟨R, _, _⟩, C) i =>
      iprop(⌜ℓ +ₕ ω ≤ L⌝ ∗ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗
        thCarriers i G ∗ Budget.unit G L acquireDepth ∗ ownFairLockLevel γ ℓ dq ∗
        isFairLock tl γ R))
    (fun (_, _, tl, _) => hl(v(&acquire) v(&tl))) (fun _ => ⊤)
    (fun (_, G, tl, γ, dq, ℓ, ⟨R, _, _⟩, C) i v =>
      iprop(⌜v = hl_val(#())⌝ ∗ ∃ κu : OblId, threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗
        Obl.fuel κu ℓ 1 ∗ ownFairLockLevel γ ℓ dq ∗ lockToken tl γ κu R ∗ R))

/-- `release tl` with a unit of `releaseDepth`: the unlock obligation `κu` among the thread's
obligations, the lock token and `R`; afterwards `κu` is gone. -/
abbrev releaseSpec : lwp.CallSpec Exp Val GF :=
  .triples (A := Layer × OblIds × Val × TicketLockName ×
      ((R : IProp GF) × (r : GF.I) ×' HasRank R r) × OblId × List ECtxItem)
    (fun _ (L, G, tl, γ, ⟨R, _, _⟩, κu, C) i =>
      iprop(threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
        Budget.unit G L releaseDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken tl γ κu R ∗ R ∗
        isFairLock tl γ R))
    (fun (_, _, tl, _) => hl(v(&release) v(&tl))) (fun _ => ⊤)
    (fun (_, G, _, _, _, κu, C) i v => iprop(⌜v = hl_val(#())⌝ ∗ threadExpr i C hl(#()) ∗
      thKids i (G.erase κu) ∗ thCarriers i (G.erase κu)))

/-- **The specification of the lock, with units.** -/
abbrev lockSpec : lwp.CallSpec Exp Val GF :=
  initSpec ∪ acquireSpec ∪ releaseSpec

/-! ## The lock's triples against a specification that contains it -/

section Triples
variable {J : lwp.CallSpec Exp Val GF} {r g : lwp.Hyp Exp Val GF}

/-- `init` against every `J` that contains `initSpec`: `TicketLock2.Budgeted.init_spec`. -/
theorem init_specX [h : initSpec.Sub J] (L : Layer) (ℓ : Layer) (i : ThreadId) (G : OblIds)
    (C : List ECtxItem) :
    ⊢@{IProp GF} l⟦J⟧⟨r, g⟩{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          Budget.unit G L initDepth }}}
        hl(v(&init) #()) @ i
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(v(&tl)) ∗
        thCarriers i G ∗ ownFairLockLevel γ ℓ (.own 1) ∗
        (∀ (E : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
          R -∗ |={E}=>m isFairLock tl γ R) }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lwp.CallSpec.lwp_call_triples h.le (L, ℓ, G, C) Std.LawfulSet.subset_refl rfl
  isplitl [Hpre]
  · iexact Hpre
  iintro %tl ⟨%γ, H⟩
  iapply HΦ $$ H

/-- `acquire` against every `J` that contains `acquireSpec`:
`TicketLock2.Budgeted.acquire_spec`. -/
theorem acquire_specX [h : acquireSpec.Sub J] (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (dq : DFrac) (ℓ : Layer) (hL : ℓ +ₕ ω ≤ L) (R : IProp GF) {t : GF.I}
    [HasRank R t] (C : List ECtxItem) :
    ⊢@{IProp GF} l⟦J⟧⟨r, g⟩{{{ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G L acquireDepth ∗ ownFairLockLevel γ ℓ dq ∗
          isFairLock tl γ R }}}
        hl(v(&acquire) v(&tl)) @ i
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗
        Obl.fuel κu ℓ 1 ∗ ownFairLockLevel γ ℓ dq ∗ lockToken tl γ κu R ∗ R }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lwp.CallSpec.lwp_call_triples h.le (L, G, tl, γ, dq, ℓ, ⟨R, t, inferInstance⟩, C)
    Std.LawfulSet.subset_refl rfl
  isplitl [Hpre]
  · isplitr
    · ipureintro
      exact hL
    · iexact Hpre
  iintro %v ⟨%hv, %κu, H⟩
  subst hv
  iapply HΦ $$ H

/-- `release` against every `J` that contains `releaseSpec`:
`TicketLock2.Budgeted.release_spec`. -/
theorem release_specX [h : releaseSpec.Sub J] (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) {t : GF.I} [HasRank R t] (κu : OblId) (C : List ECtxItem) :
    ⊢@{IProp GF} l⟦J⟧⟨r, g⟩{{{ threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G L releaseDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗
          lockToken tl γ κu R ∗ R ∗ isFairLock tl γ R }}}
        hl(v(&release) v(&tl)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lwp.CallSpec.lwp_call_triples h.le (L, G, tl, γ, ⟨R, t, inferInstance⟩, κu, C)
    Std.LawfulSet.subset_refl rfl
  isplitl [Hpre]
  · iexact Hpre
  iintro %v ⟨%hv, H⟩
  subst hv
  iapply HΦ $$ H

end Triples

/-! ## Closing -/

/-- **The lock closes its specification**: client code against `lockSpec ∪ J` is client code
against `J`. -/
theorem lockSpec_close {J : lwp.CallSpec Exp Val GF} {i : ThreadId} {E : CoPset} {e : Exp}
    {Φ : Val → IProp GF} :
    lWP[lockSpec ∪ J] e @ i; E {{ Φ }} ⊢ lWP[J] e @ i; E {{ Φ }} := by
  have hJ : (lockSpec ∪ J).Sub (initSpec ∪ (acquireSpec ∪ (releaseSpec ∪ J))) := inferInstance
  refine (lwp_mono_iface hJ.le).trans ?_
  refine Entails.trans (lwp.CallSpec.lwp_close_triples ?_) ?_
  · rintro ⟨L, ℓ, G, C⟩ i
    refine Entails.trans ?_ lwp_of_empty
    iintro Hpre
    iapply TicketLock2.Budgeted.init_spec L ℓ i G C $$ Hpre
    iintro %tl %γ H
    iexists γ
    iexact H
  refine Entails.trans (lwp.CallSpec.lwp_close_triples ?_) ?_
  · rintro ⟨L, G, tl, γ, dq, ℓ, ⟨R, t, _⟩, C⟩ i
    refine Entails.trans ?_ lwp_of_empty
    iintro ⟨%hL, Hpre⟩
    iapply TicketLock2.Budgeted.acquire_spec L i G tl γ dq ℓ hL R C $$ Hpre
    iintro %κu H
    isplitr
    · ipureintro
      rfl
    iexists κu
    iexact H
  refine lwp.CallSpec.lwp_close_triples ?_
  rintro ⟨L, G, tl, γ, ⟨R, t, _⟩, κu, C⟩ i
  refine Entails.trans ?_ lwp_of_empty
  iintro Hpre
  iapply TicketLock2.Budgeted.release_spec L i G tl γ R κu C $$ Hpre
  iintro H
  isplitr
  · ipureintro
    rfl
  iexact H

end Iface

end Lantana.HeapLang.Examples.TicketLock2Iface.Budgeted
