/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2
public import Lantana.ProgramLogic.Ranks.AtWorld

/-! # The starvation-free ticket lock as a library of operations

The three functions of `Lantana.HeapLang.Examples.TicketLock2` as call specifications given by
triples (`Lantana/ProgramLogic/CallSpec.lean`): `initSpec m`, `acquireSpec m`, `releaseSpec m`
have the pre- and postconditions of the lock's `init_spec`, `acquire_spec` and `release_spec` at
the measure `m`, called at `⊤`. `lockSpec μi μa μr` is their union.

* `init_specX`, `acquire_specX`, `release_specX`: the lock's triples at `lWP[J]⟨r, g⟩`, for every
  `J` that contains the operation (`lwp.CallSpec.lwp_call_triples`), which a client calls as it
  would call the lock's specifications.
* `lockSpec_close`: the lock's functions close its specification at the measures of their
  specifications (`lwp.CallSpec.lwp_close_triples`): client code against
  `lockSpec μi μa μr ∪ J` is client code against `J`.

The clients are in `TicketLock2IfaceClient.lean` and `TicketLock2IfaceContended.lean`. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2Iface

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock2 (init acquire release TicketLock2G TicketLockName
  isFairLock lockToken ownFairLockLevel aleph)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

section Iface
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock2G GF] [FairChoices Idx]

/-! ## The operations -/

/-- `init #()` at the measure `m`; the caller chooses the level `ℓ` of the new lock. -/
abbrev initSpec (m : Measure) : lwp.CallSpec Exp Val GF :=
  .triples (A := Layer × OblIds × List ECtxItem)
    (fun _ (_, G, C) i =>
      iprop(threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗ Obl.fuels G m))
    (fun _ => hl(v(&init) #())) (fun _ => ⊤)
    (fun (ℓ, G, C) i tl => iprop(∃ γ : TicketLockName, threadExpr i C hl(v(&tl)) ∗
      thCarriers i G ∗ ownFairLockLevel γ ℓ (.own 1) ∗
      (∀ (E : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
        R -∗ |={E}=>m isFairLock tl γ R)))

/-- `acquire tl` at the measure `m`: the thread's obligations `G` with fuel at the layer
`ℓ + aleph`, above the tickets of the lock of the level `ℓ`; afterwards the unlock obligation
`κu`, with fuel of the measure `μ` the caller chooses. -/
abbrev acquireSpec (m : Measure) : lwp.CallSpec Exp Val GF :=
  .triples (A := Measure × OblIds × Val × TicketLockName × DFrac × Layer ×
      ((R : IProp GF) × (r : GF.I) ×' HasRank R r) × List ECtxItem)
    (fun _ (_, G, tl, γ, dq, ℓ, ⟨R, _, _⟩, C) i =>
      iprop(threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
        ([∗set] g ∈ G, Obl.fuel g (ℓ +ₕ aleph) m) ∗ ownFairLockLevel γ ℓ dq ∗
        isFairLock tl γ R))
    (fun (_, _, tl, _) => hl(v(&acquire) v(&tl))) (fun _ => ⊤)
    (fun (μ, G, tl, γ, dq, ℓ, ⟨R, _, _⟩, C) i v =>
      iprop(⌜v = hl_val(#())⌝ ∗ ∃ κu : OblId, threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗
        Obl.fuel κu ℓ μ ∗ ownFairLockLevel γ ℓ dq ∗ lockToken tl γ κu R ∗ R))

/-- `release tl` at the measure `m`: the unlock obligation `κu` among the thread's obligations,
the lock token and `R`; afterwards `κu` is gone. -/
abbrev releaseSpec (m : Measure) : lwp.CallSpec Exp Val GF :=
  .triples (A := OblIds × Val × TicketLockName × ((R : IProp GF) × (r : GF.I) ×' HasRank R r) ×
      OblId × List ECtxItem)
    (fun _ (G, tl, γ, ⟨R, _, _⟩, κu, C) i =>
      iprop(threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
        Obl.fuels G m ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken tl γ κu R ∗ R ∗
        isFairLock tl γ R))
    (fun (_, tl, _) => hl(v(&release) v(&tl))) (fun _ => ⊤)
    (fun (G, _, _, _, κu, C) i v => iprop(⌜v = hl_val(#())⌝ ∗ threadExpr i C hl(#()) ∗
      thKids i (G.erase κu) ∗ thCarriers i (G.erase κu)))

/-- **The specification of the lock**, at the measures `μi`, `μa`, `μr` of its three
functions. -/
abbrev lockSpec (μi μa μr : Measure) : lwp.CallSpec Exp Val GF :=
  initSpec μi ∪ acquireSpec μa ∪ releaseSpec μr

/-! ## The lock's triples against a specification that contains it -/

section Triples
variable {J : lwp.CallSpec Exp Val GF} {r g : lwp.Hyp Exp Val GF}

/-- `init` against every `J` that contains `initSpec μi`: `TicketLock2.init_spec` at the
measure `μi`. -/
theorem init_specX (μi : Measure) [h : (initSpec μi).Sub J] (ℓ : Layer) (i : ThreadId)
    (G : OblIds) (C : List ECtxItem) :
    ⊢@{IProp GF} l⟦J⟧⟨r, g⟩{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          Obl.fuels G μi }}}
        hl(v(&init) #()) @ i
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(v(&tl)) ∗
        thCarriers i G ∗ ownFairLockLevel γ ℓ (.own 1) ∗
        (∀ (E : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
          R -∗ |={E}=>m isFairLock tl γ R) }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lwp.CallSpec.lwp_call_triples h.le (ℓ, G, C) Std.LawfulSet.subset_refl rfl
  isplitl [Hpre]
  · iexact Hpre
  iintro %tl ⟨%γ, H⟩
  iapply HΦ $$ H

/-- `acquire` against every `J` that contains `acquireSpec μa`: `TicketLock2.acquire_spec` at
the measure `μa`. -/
theorem acquire_specX (μa : Measure) [h : (acquireSpec μa).Sub J] (μ : Measure) (i : ThreadId)
    (G : OblIds) (tl : Val) (γ : TicketLockName) (dq : DFrac) (ℓ : Layer) (R : IProp GF)
    {t : GF.I} [HasRank R t] (C : List ECtxItem) :
    ⊢@{IProp GF} l⟦J⟧⟨r, g⟩{{{ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g (ℓ +ₕ aleph) μa) ∗
          ownFairLockLevel γ ℓ dq ∗ isFairLock tl γ R }}}
        hl(v(&acquire) v(&tl)) @ i
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗
        Obl.fuel κu ℓ μ ∗ ownFairLockLevel γ ℓ dq ∗ lockToken tl γ κu R ∗ R }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lwp.CallSpec.lwp_call_triples h.le (μ, G, tl, γ, dq, ℓ, ⟨R, t, inferInstance⟩, C)
    Std.LawfulSet.subset_refl rfl
  isplitl [Hpre]
  · iexact Hpre
  iintro %v ⟨%hv, %κu, H⟩
  subst hv
  iapply HΦ $$ H

/-- `release` against every `J` that contains `releaseSpec μr`: `TicketLock2.release_spec` at
the measure `μr`. -/
theorem release_specX (μr : Measure) [h : (releaseSpec μr).Sub J] (i : ThreadId) (G : OblIds)
    (tl : Val) (γ : TicketLockName) (R : IProp GF) {t : GF.I} [HasRank R t] (κu : OblId)
    (C : List ECtxItem) :
    ⊢@{IProp GF} l⟦J⟧⟨r, g⟩{{{ threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ Obl.fuels G μr ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗
          lockToken tl γ κu R ∗ R ∗ isFairLock tl γ R }}}
        hl(v(&release) v(&tl)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lwp.CallSpec.lwp_call_triples h.le (G, tl, γ, ⟨R, t, inferInstance⟩, κu, C)
    Std.LawfulSet.subset_refl rfl
  isplitl [Hpre]
  · iexact Hpre
  iintro %v ⟨%hv, H⟩
  subst hv
  iapply HΦ $$ H

end Triples

/-! ## Closing -/

/-- **The lock closes its specification**, at the measures of its functions' specifications:
client code against `lockSpec μi μa μr ∪ J` is client code against `J`. -/
theorem lockSpec_close : ∃ μi μa μr : Measure, ∀ {J : lwp.CallSpec Exp Val GF} {i : ThreadId}
    {E : CoPset} {e : Exp} {Φ : Val → IProp GF},
    lWP[lockSpec μi μa μr ∪ J] e @ i; E {{ Φ }} ⊢ lWP[J] e @ i; E {{ Φ }} := by
  obtain ⟨μi, hi⟩ := TicketLock2.init_spec (GF := GF)
  obtain ⟨μa, ha⟩ := TicketLock2.acquire_spec (GF := GF)
  obtain ⟨μr, hr⟩ := TicketLock2.release_spec (GF := GF)
  refine ⟨μi, μa, μr, fun {J i E e Φ} => ?_⟩
  have hJ : (lockSpec μi μa μr ∪ J).Sub (initSpec μi ∪ (acquireSpec μa ∪ (releaseSpec μr ∪ J))) :=
    inferInstance
  refine (lwp_mono_iface hJ.le).trans ?_
  refine Entails.trans (lwp.CallSpec.lwp_close_triples ?_) ?_
  · rintro ⟨ℓ, G, C⟩ i
    refine Entails.trans ?_ lwp_of_empty
    iintro Hpre
    iapply hi ℓ i G C $$ Hpre
    iintro %tl %γ H
    iexists γ
    iexact H
  refine Entails.trans (lwp.CallSpec.lwp_close_triples ?_) ?_
  · rintro ⟨μ, G, tl, γ, dq, ℓ, ⟨R, t, _⟩, C⟩ i
    refine Entails.trans ?_ lwp_of_empty
    iintro Hpre
    iapply ha μ i G tl γ dq ℓ R C $$ Hpre
    iintro %κu H
    isplitr
    · ipureintro
      rfl
    iexists κu
    iexact H
  refine lwp.CallSpec.lwp_close_triples ?_
  rintro ⟨G, tl, γ, ⟨R, t, _⟩, κu, C⟩ i
  refine Entails.trans ?_ lwp_of_empty
  iintro Hpre
  iapply hr i G tl γ R κu C $$ Hpre
  iintro H
  isplitr
  · ipureintro
    rfl
  iexact H

end Iface

end Lantana.HeapLang.Examples.TicketLock2Iface
