import Lantana.HeapLang.Examples.TicketLock

/-! Scheme: a class spec for a function that waits.  The ticket lock's `acquire` waits on the
holder's promise at layer `ℓ`, and its measure holds a wait package.  Its class is any layer above
`ℓ.succ`. -/

noncomputable section
namespace Proto.ClassLock

open Iris Iris.BI Iris.Std Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal Lantana.AuthMra
open scoped Iris.Std.PartialMap

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [TicketLockG GF]
  [FairChoices Idx]

/-- `acquire` asks for one unit of each bill obligation at a layer `c` above `ℓ.succ`.  The
statement is `TicketLock.acquire_spec`'s with that fuel and no quantified measure. -/
theorem acquire_spec_class (c : Layer) (lc : Fuel) (m : Measure) (i : ThreadId) (G : OblIds)
    (tl : Val) (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (hc : ℓ.succ < c)
    (R : IProp GF) (E : CoPset) (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g c 1) ∗ (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗
          isFairLock tl γ R }}}
        hl(v(&acquire) v(&tl)) @ i; E
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ m ∗
        (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗ lockToken γ κu ∗ R }}} := by
  obtain ⟨μ, h⟩ := acquire_spec (GF := GF) (Idx := Idx)
  iintro %Φ !> ⟨HT, HK, HG, HF, AL, CF, #IFL⟩ HΦ
  imod Obl.fuel_extend_set G hc μ $$ HF with HF
  iapply h lc m i G tl γ dq₁ dq₂ ℓ R E hE C $$ [HT HK HG HF AL CF]
  · iframe
    iexact IFL
  iexact HΦ

end Proto.ClassLock
