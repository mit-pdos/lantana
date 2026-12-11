/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.TicketLock2
public import Lantana.ProgramLogic.Call

/-! # The starvation-free ticket lock as an interface, with units

The three functions of `Lantana.HeapLang.Examples.TicketLock2` as operations
(`Lantana/ProgramLogic/Call.lean`): `initSpec`, `acquireSpec`, `releaseSpec` have the pre- and
postconditions of the specifications of `TicketLock2.Budgeted`, with a unit of the lock's depth in
fuel of the caller's layer, called at `⊤`. `lockIface` is their union, `lockX` client code
against it.

* `init_specX`, `acquire_specX`, `release_specX`: the lock's triples at `lWP⟨lockX, lockX⟩`
  (`lwp_call`), which a client calls as it would call the lock's specifications.
* `LockSpec`, `lockSpec`: the lock implements its operations (`lwp.CallSpec.Implements`).
* `lockX_link`, `lwp_lockX_link`: client code against the lock is a plain `lWP`.

The clients are in `TicketLock2IfaceClient.lean` and `TicketLock2IfaceContended.lean`. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2Iface.Budgeted

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock2 (init acquire release TicketLock2G TicketLockName
  isFairLock lockToken ownFairLockLevel)
open Lantana.HeapLang.Examples.TicketLock2.Budgeted (initDepth acquireDepth releaseDepth)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

section Iface
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock2G GF] [FairChoices Idx]

/-! ## The operations -/

/-- `init #()` with a unit of `initDepth` in fuel of the layer `L`; the caller chooses the level
`ℓ` of the new lock. -/
abbrev initSpec : lwp.CallSpec Exp Val GF where
  Arg := Layer × Layer × OblIds × List ECtxItem
  call _ := hl(v(&init) #())
  mask _ E := E = ⊤
  pre _ := fun (L, _, G, C) i =>
    iprop(threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗ Budget.unit G L initDepth)
  post := fun (_, ℓ, G, C) i tl => iprop(∃ γ : TicketLockName, threadExpr i C hl(v(&tl)) ∗
    thCarriers i G ∗ ownFairLockLevel γ ℓ (.own 1) ∗
    (∀ (E : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
      R -∗ |={E}=>m isFairLock tl γ R))

/-- `acquire tl` with a unit of `acquireDepth` in fuel of a layer `L` at or above `ℓ + ω`, for
the lock of the level `ℓ`; afterwards the unlock obligation `κu`, with one unit of fuel at
`ℓ`. -/
abbrev acquireSpec : lwp.CallSpec Exp Val GF where
  Arg := Layer × OblIds × Val × TicketLockName × DFrac × Layer ×
    ((R : IProp GF) × (r : GF.I) ×' HasRank R r) × List ECtxItem
  call := fun (_, _, tl, _) => hl(v(&acquire) v(&tl))
  mask _ E := E = ⊤
  pre _ := fun (L, G, tl, γ, dq, ℓ, ⟨R, _, _⟩, C) i =>
    iprop(⌜ℓ +ₕ ω ≤ L⌝ ∗ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗
      thCarriers i G ∗ Budget.unit G L acquireDepth ∗ ownFairLockLevel γ ℓ dq ∗
      isFairLock tl γ R)
  post := fun (_, G, tl, γ, dq, ℓ, ⟨R, _, _⟩, C) i v =>
    iprop(⌜v = hl_val(#())⌝ ∗ ∃ κu : OblId, threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
      thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ 1 ∗
      ownFairLockLevel γ ℓ dq ∗ lockToken tl γ κu R ∗ R)

/-- `release tl` with a unit of `releaseDepth`: the unlock obligation `κu` among the thread's
obligations, the lock token and `R`; afterwards `κu` is gone. -/
abbrev releaseSpec : lwp.CallSpec Exp Val GF where
  Arg := Layer × OblIds × Val × TicketLockName × ((R : IProp GF) × (r : GF.I) ×' HasRank R r) ×
    OblId × List ECtxItem
  call := fun (_, _, tl, _) => hl(v(&release) v(&tl))
  mask _ E := E = ⊤
  pre _ := fun (L, G, tl, γ, ⟨R, _, _⟩, κu, C) i =>
    iprop(threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
      Budget.unit G L releaseDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken tl γ κu R ∗ R ∗
      isFairLock tl γ R)
  post := fun (_, G, _, _, _, κu, C) i v => iprop(⌜v = hl_val(#())⌝ ∗ threadExpr i C hl(#()) ∗
    thKids i (G.erase κu) ∗ thCarriers i (G.erase κu))

/-- **The interface of the lock, with units.** -/
abbrev lockIface : lwp.Iface Exp Val GF :=
  initSpec.iface ∪ acquireSpec.iface ∪ releaseSpec.iface

/-- Client code against the lock. -/
abbrev lockX : lwp.Hyp Exp Val GF :=
  lwp.client .NotStuck lockIface

/-! ## The lock's triples against the interface -/

/-- `init` against the interface: `TicketLock2.Budgeted.init_spec`. -/
theorem init_specX (L : Layer) (ℓ : Layer) (i : ThreadId) (G : OblIds) (C : List ECtxItem) :
    ⊢@{IProp GF} l⟨lockX, lockX⟩{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          Budget.unit G L initDepth }}}
        hl(v(&init) #()) @ i
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(v(&tl)) ∗
        thCarriers i G ∗ ownFairLockLevel γ ℓ (.own 1) ∗
        (∀ (E : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
          R -∗ |={E}=>m isFairLock tl γ R) }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lwp_call initSpec (L, ℓ, G, C) rfl $$ Hpre
  iintro %tl ⟨%γ, H⟩
  iapply HΦ $$ H

/-- `acquire` against the interface: `TicketLock2.Budgeted.acquire_spec`. -/
theorem acquire_specX (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val) (γ : TicketLockName)
    (dq : DFrac) (ℓ : Layer) (h : ℓ +ₕ ω ≤ L) (R : IProp GF) {r : GF.I} [HasRank R r]
    (C : List ECtxItem) :
    ⊢@{IProp GF} l⟨lockX, lockX⟩{{{ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G L acquireDepth ∗ ownFairLockLevel γ ℓ dq ∗
          isFairLock tl γ R }}}
        hl(v(&acquire) v(&tl)) @ i
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗
        Obl.fuel κu ℓ 1 ∗ ownFairLockLevel γ ℓ dq ∗ lockToken tl γ κu R ∗ R }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lwp_call acquireSpec (L, G, tl, γ, dq, ℓ, ⟨R, r, inferInstance⟩, C) rfl $$ [Hpre]
  · isplitr
    · ipureintro
      exact h
    · iexact Hpre
  iintro %v ⟨%hv, %κu, H⟩
  subst hv
  iapply HΦ $$ H

/-- `release` against the interface: `TicketLock2.Budgeted.release_spec`. -/
theorem release_specX (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val) (γ : TicketLockName)
    (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId) (C : List ECtxItem) :
    ⊢@{IProp GF} l⟨lockX, lockX⟩{{{ threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G L releaseDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗
          lockToken tl γ κu R ∗ R ∗ isFairLock tl γ R }}}
        hl(v(&release) v(&tl)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lwp_call releaseSpec (L, G, tl, γ, ⟨R, r, inferInstance⟩, κu, C) rfl $$ Hpre
  iintro %v ⟨%hv, H⟩
  subst hv
  iapply HΦ $$ H

/-! ## Linking -/

/-- The lock implements its three operations. -/
def LockSpec : Prop :=
  ∀ X : lwp.Hyp Exp Val GF, initSpec.Implements .NotStuck iprop(emp) X ∧
    acquireSpec.Implements .NotStuck iprop(emp) X ∧ releaseSpec.Implements .NotStuck iprop(emp) X

/-- The lock's budgeted specifications implement its operations. -/
theorem lockSpec [FullDomain GF] : LockSpec (GF := GF) := by
  refine fun X => ⟨?_, ?_, ?_⟩
  · rintro ⟨L, ℓ, G, C⟩ i _ rfl
    iintro ⟨-, Hpre⟩
    iapply TicketLock2.Budgeted.init_spec L ℓ i G C $$ Hpre
    iintro %tl %γ H
    iexists γ
    iexact H
  · rintro ⟨L, G, tl, γ, dq, ℓ, ⟨R, r, _⟩, C⟩ i _ rfl
    iintro ⟨-, %h, Hpre⟩
    iapply TicketLock2.Budgeted.acquire_spec L i G tl γ dq ℓ h R C $$ Hpre
    iintro %κu H
    isplitr
    · ipureintro
      rfl
    iexists κu
    iexact H
  · rintro ⟨L, G, tl, γ, ⟨R, r, _⟩, κu, C⟩ i _ rfl
    iintro ⟨-, Hpre⟩
    iapply TicketLock2.Budgeted.release_spec L i G tl γ R κu C $$ Hpre
    iintro H
    isplitr
    · ipureintro
      rfl
    iexact H

section Link
variable [FullDomain GF]

/-- **Linking**: client code against the lock is a plain `lWP`. -/
theorem lockX_link {i : ThreadId} {E : CoPset} {e : Exp} {Φ : Val → IProp GF} :
    lockX (i, E, e, Φ) ⊢ lWP e @ Stuckness.NotStuck; i; E {{ Φ }} :=
  emp_sep.2.trans <| lwpI_link_closed <|
    lwpI_link_union (lwpI_link_union (lockSpec _).1.link (lockSpec _).2.1.link)
      (lockSpec _).2.2.link

/-- Linking, from `lWP⟨lockX, lockX⟩`, where clients are proved. -/
theorem lwp_lockX_link {i : ThreadId} {E : CoPset} {e : Exp} {Φ : Val → IProp GF} :
    lWP⟨lockX, lockX⟩ e @ Stuckness.NotStuck; i; E {{ Φ }} ⊢
      lWP e @ Stuckness.NotStuck; i; E {{ Φ }} :=
  lwp_lwpI_self_apply.trans lockX_link

end Link

end Iface

end Lantana.HeapLang.Examples.TicketLock2Iface.Budgeted
