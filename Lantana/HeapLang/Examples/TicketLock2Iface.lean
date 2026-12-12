/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2
public import Lantana.ProgramLogic.Call

/-! # The starvation-free ticket lock as an interface

The three functions of `Lantana.HeapLang.Examples.TicketLock2` as operations
(`Lantana/ProgramLogic/Call.lean`): `initSpec m`, `acquireSpec m`, `releaseSpec m` have the pre-
and postconditions of the lock's `init_spec`, `acquire_spec` and `release_spec` at the measure
`m`, called at `⊤`. `lockIface μi μa μr` is their union, `lockX μi μa μr` client code against it.

* `init_specX`, `acquire_specX`, `release_specX`: the lock's triples at `lWP⟨lockX, lockX⟩`
  (`lwp_call`), which a client calls as it would call the lock's specifications.
* `LockSpec μi μa μr`: the lock implements its operations (`lwp.CallSpec.Implements`), at the
  measures of its specifications (`lockSpec_exists`).
* `lockX_link`, `lwp_lockX_link`: client code against the lock is a plain `lWP`.

The clients are in `TicketLock2IfaceClient.lean` and `TicketLock2IfaceContended.lean`. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2Iface

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock2 (init acquire release TicketLock2G TicketLockName
  isFairLock lockToken ownFairLockLevel aleph)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

section Iface
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [HeapGS GF.I GF.G]
  [TicketLock2G GF] [FairChoices Idx]

/-! ## The operations -/

/-- `init #()` at the measure `m`; the caller chooses the level `ℓ` of the new lock. -/
abbrev initSpec (m : Measure) : lwp.CallSpec Exp Val (IProp GF) where
  Arg := Layer × OblIds × List ECtxItem
  call _ := hl(v(&init) #())
  mask _ E := E = ⊤
  pre _ := fun (_, G, C) i =>
    iprop(threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗ Obl.fuels G m)
  post := fun (ℓ, G, C) i tl => iprop(∃ γ : TicketLockName, threadExpr i C hl(v(&tl)) ∗
    thCarriers i G ∗ ownFairLockLevel γ ℓ (.own 1) ∗
    (∀ (E : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
      R -∗ |={E}=>m isFairLock tl γ R))

/-- `acquire tl` at the measure `m`: the thread's obligations `G` with fuel at the layer
`ℓ + aleph`, above the tickets of the lock of the level `ℓ`; afterwards the unlock obligation
`κu`, with fuel of the measure `μ` the caller chooses. -/
abbrev acquireSpec (m : Measure) : lwp.CallSpec Exp Val (IProp GF) where
  Arg := Measure × OblIds × Val × TicketLockName × DFrac × Layer ×
    ((R : IProp GF) × (r : GF.I) ×' HasRank R r) × List ECtxItem
  call := fun (_, _, tl, _) => hl(v(&acquire) v(&tl))
  mask _ E := E = ⊤
  pre _ := fun (_, G, tl, γ, dq, ℓ, ⟨R, _, _⟩, C) i =>
    iprop(threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
      ([∗set] g ∈ G, Obl.fuel g (ℓ +ₕ aleph) m) ∗ ownFairLockLevel γ ℓ dq ∗ isFairLock tl γ R)
  post := fun (μ, G, tl, γ, dq, ℓ, ⟨R, _, _⟩, C) i v =>
    iprop(⌜v = hl_val(#())⌝ ∗ ∃ κu : OblId, threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
      thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ μ ∗
      ownFairLockLevel γ ℓ dq ∗ lockToken tl γ κu R ∗ R)

/-- `release tl` at the measure `m`: the unlock obligation `κu` among the thread's obligations,
the lock token and `R`; afterwards `κu` is gone. -/
abbrev releaseSpec (m : Measure) : lwp.CallSpec Exp Val (IProp GF) where
  Arg := OblIds × Val × TicketLockName × ((R : IProp GF) × (r : GF.I) ×' HasRank R r) × OblId ×
    List ECtxItem
  call := fun (_, tl, _) => hl(v(&release) v(&tl))
  mask _ E := E = ⊤
  pre _ := fun (G, tl, γ, ⟨R, _, _⟩, κu, C) i =>
    iprop(threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
      Obl.fuels G m ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken tl γ κu R ∗ R ∗ isFairLock tl γ R)
  post := fun (G, _, _, _, κu, C) i v => iprop(⌜v = hl_val(#())⌝ ∗ threadExpr i C hl(#()) ∗
    thKids i (G.erase κu) ∗ thCarriers i (G.erase κu))

/-- **The interface of the lock**, at the measures `μi`, `μa`, `μr` of its three functions. -/
abbrev lockIface (μi μa μr : Measure) : lwp.Iface Exp Val (IProp GF) :=
  (initSpec μi).iface ∪ (acquireSpec μa).iface ∪ (releaseSpec μr).iface

/-- Client code against the lock. -/
abbrev lockX (μi μa μr : Measure) : lwp.Hyp Exp Val (IProp GF) :=
  lwp.client .NotStuck (lockIface μi μa μr)

/-! ## The lock's triples against the interface -/

/-- `init` against the interface: `TicketLock2.init_spec` at the measure `μi`. -/
theorem init_specX (μi μa μr : Measure) (ℓ : Layer) (i : ThreadId) (G : OblIds)
    (C : List ECtxItem) :
    ⊢@{IProp GF} l⟨lockX μi μa μr, lockX μi μa μr⟩{{{ threadExpr i C hl(v(&init) #()) ∗
          thCarriers i G ∗ Obl.fuels G μi }}}
        hl(v(&init) #()) @ i
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(v(&tl)) ∗
        thCarriers i G ∗ ownFairLockLevel γ ℓ (.own 1) ∗
        (∀ (E : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
          R -∗ |={E}=>m isFairLock tl γ R) }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lwp_call (initSpec μi) (ℓ, G, C) rfl $$ Hpre
  iintro %tl ⟨%γ, H⟩
  iapply HΦ $$ H

/-- `acquire` against the interface: `TicketLock2.acquire_spec` at the measure `μa`. -/
theorem acquire_specX (μi μa μr : Measure) (μ : Measure) (i : ThreadId) (G : OblIds)
    (tl : Val) (γ : TicketLockName) (dq : DFrac) (ℓ : Layer) (R : IProp GF) {r : GF.I}
    [HasRank R r] (C : List ECtxItem) :
    ⊢@{IProp GF} l⟨lockX μi μa μr, lockX μi μa μr⟩{{{ threadExpr i C hl(v(&acquire) v(&tl)) ∗
          thKids i G ∗ thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g (ℓ +ₕ aleph) μa) ∗
          ownFairLockLevel γ ℓ dq ∗ isFairLock tl γ R }}}
        hl(v(&acquire) v(&tl)) @ i
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗
        Obl.fuel κu ℓ μ ∗ ownFairLockLevel γ ℓ dq ∗ lockToken tl γ κu R ∗ R }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lwp_call (acquireSpec μa) (μ, G, tl, γ, dq, ℓ, ⟨R, r, inferInstance⟩, C) rfl $$ Hpre
  iintro %v ⟨%hv, %κu, H⟩
  subst hv
  iapply HΦ $$ H

/-- `release` against the interface: `TicketLock2.release_spec` at the measure `μr`. -/
theorem release_specX (μi μa μr : Measure) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId)
    (C : List ECtxItem) :
    ⊢@{IProp GF} l⟨lockX μi μa μr, lockX μi μa μr⟩{{{ threadExpr i C hl(v(&release) v(&tl)) ∗
          thKids i G ∗ thCarriers i G ∗ Obl.fuels G μr ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗
          lockToken tl γ κu R ∗ R ∗ isFairLock tl γ R }}}
        hl(v(&release) v(&tl)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lwp_call (releaseSpec μr) (G, tl, γ, ⟨R, r, inferInstance⟩, κu, C) rfl $$ Hpre
  iintro %v ⟨%hv, H⟩
  subst hv
  iapply HΦ $$ H

/-! ## Linking -/

/-- The lock implements its three operations at the measures `μi`, `μa`, `μr`. -/
def LockSpec (μi μa μr : Measure) : Prop :=
  ∀ X : lwp.Hyp Exp Val (IProp GF), (initSpec μi).Implements .NotStuck iprop(emp) X ∧
    (acquireSpec μa).Implements .NotStuck iprop(emp) X ∧
    (releaseSpec μr).Implements .NotStuck iprop(emp) X

/-- The lock's specifications implement its operations, at their measures. -/
theorem lockSpec_exists :
    ∃ μi μa μr : Measure, LockSpec (GF := GF) μi μa μr := by
  obtain ⟨μi, hi⟩ := TicketLock2.init_spec (GF := GF)
  obtain ⟨μa, ha⟩ := TicketLock2.acquire_spec (GF := GF)
  obtain ⟨μr, hr⟩ := TicketLock2.release_spec (GF := GF)
  refine ⟨μi, μa, μr, fun X => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨ℓ, G, C⟩ i _ rfl
    iintro ⟨-, Hpre⟩
    iapply hi ℓ i G C $$ Hpre
    iintro %tl %γ H
    iexists γ
    iexact H
  · rintro ⟨μ, G, tl, γ, dq, ℓ, ⟨R, r, _⟩, C⟩ i _ rfl
    iintro ⟨-, Hpre⟩
    iapply ha μ i G tl γ dq ℓ R C $$ Hpre
    iintro %κu H
    isplitr
    · ipureintro
      rfl
    iexists κu
    iexact H
  · rintro ⟨G, tl, γ, ⟨R, r, _⟩, κu, C⟩ i _ rfl
    iintro ⟨-, Hpre⟩
    iapply hr i G tl γ R κu C $$ Hpre
    iintro H
    isplitr
    · ipureintro
      rfl
    iexact H

section Link
variable {μi μa μr : Measure} (h : LockSpec (GF := GF) μi μa μr)
include h

/-- **Linking**: client code against the lock is a plain `lWP`. -/
theorem lockX_link {i : ThreadId} {E : CoPset} {e : Exp} {Φ : Val → IProp GF} :
    lockX μi μa μr (i, E, e, Φ) ⊢ lWP e @ Stuckness.NotStuck; i; E {{ Φ }} :=
  emp_sep.2.trans <| lwpI_link_closed <|
    lwpI_link_union (lwpI_link_union (h _).1.link (h _).2.1.link) (h _).2.2.link

/-- Linking, from `lWP⟨lockX, lockX⟩`, where clients are proved. -/
theorem lwp_lockX_link {i : ThreadId} {E : CoPset} {e : Exp} {Φ : Val → IProp GF} :
    lWP⟨lockX μi μa μr, lockX μi μa μr⟩ e @ Stuckness.NotStuck; i; E {{ Φ }} ⊢
      lWP e @ Stuckness.NotStuck; i; E {{ Φ }} :=
  lwp_lwpI_self_apply.trans (lockX_link h)

end Link

end Iface

end Lantana.HeapLang.Examples.TicketLock2Iface
