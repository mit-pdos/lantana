/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Examples.NodeInvariants

/-! # `traverse` by coinduction with hypotheses

The specification of `traverse` of `Examples/NodeInvariants.lean`, proved with `gwp_coind`
(`Program/GWeakestPre.lean`) instead of `wp_pcoind`: `gwp_traverse` at any hypotheses, and
`traverse_spec_gwp` for `wp`. The body is stepped through with the tactics of `wp`, the plain
specification `wp_node_load` is applied inside it, and the recursive call is closed by `gwp_base`
and the hypothesis. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace NodeInvariants
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Loc Exp Val)
open scoped Lattice

variable {I : Type} [Rank I] {G : Type} [UCMRA G] {N : Name → Prop} {r : I}
  {Φ : Val → NProp I G} [hΦ : ∀ v, HasRank (Φ v) r] {S E : NSet (IName I)}
  {R R' : NSet (IName I) × Exp × (Val → NProp I G) → NProp I G}

/-- `traverse` from any node, at any coinduction hypotheses `R R'`. -/
theorem gwp_traverse (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    ⊢ ∀ l : Loc, isNode N l Φ -∗
      gwp S (nodeDec N) R R' E hl(v(&traverseV) #l) (fun _ => iprop(True)) := by
  refine Entails.trans ?_ gwp_coind
  iintro - !> %g - #CIH %l #H
  hl_rec
  dsimp only [traverseBody]
  hl_norm
  hl_bind
  iapply wp_node_load (Q := fun _ => iprop(emp)) hS hE $$ H
  · iintro %v HΦ
    isplitl [HΦ]
    · iexact HΦ
    · iempintro
  · iintro %v %nxt - #Hn
    icases Hn with (%hn | ⟨%l', %hn, #H'⟩)
    · subst hn
      hl_pures
      hl_value
      itrivial
    · subst hn
      hl_pures
      iapply gwp_base
      iapply CIH $$ H'

/-- `traverse` from a node is safe, by `gwp_traverse` at no hypotheses. -/
theorem traverse_spec_gwp (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) {l : Loc} :
    isNode N l Φ ⊢ wp S (nodeDec N) E hl(v(&traverseV) #l) (fun _ => iprop(True)) := by
  iintro #H
  iapply gwp_bot.1
  iapply gwp_traverse hS hE $$ %l H

/-! ## Checks

At `⊥ ⊥` the rules leave goals at `⊥ ⊥`; a plain `wp` hypothesis closes a `gwp` goal; an
invariant opened around an atomic step turns a `gwp` goal into a plain `wp` goal. -/

section Checks

variable {Ψ : Val → NProp I G} {l : Loc} {w : Val}

example : gwp S (nodeDec N) ⊥ ⊥ E hl(v(&w)) Ψ ⊢
    gwp S (nodeDec N) ⊥ ⊥ E hl((λ x, x) ((λ y, y) v(&w))) Ψ := by
  iintro H
  hl_pures
  iexact H

example : gwp S (nodeDec N) ⊥ ⊥ E hl(!#l) (fun v => gwp S (nodeDec N) ⊥ ⊥ E hl(snd(v(&v))) Ψ) ⊢
    gwp S (nodeDec N) ⊥ ⊥ E hl(snd(!#l)) Ψ := by
  iintro H
  hl_bind
  iexact H

example : wp S (nodeDec N) E hl(!#l) Ψ ⊢ gwp S (nodeDec N) R R' E hl(!#l) Ψ := by
  iintro H
  iexact H

example (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    ⊢ isNode N l Φ -∗ (∀ v nxt, Φ v -∗ isNext N nxt Φ -∗ Φ v ∗ Ψ hl_val((&v, &nxt))) -∗
      gwp S (nodeDec N) R R' E hl(!#l) Ψ := by
  iintro #H HΨ
  imod isNode_acc hS hE $$ H with ⟨⟨%v, %nxt, Hl, HΦ, #Hn⟩, Hclose⟩
  iapply wp_load $$ Hl
  iintro Hl
  icases HΨ $$ HΦ Hn with ⟨HΦ, HΨ⟩
  imod Hclose $$ [Hl HΦ]
  · iexists v, nxt
    isplitl [Hl]
    · iexact Hl
    isplitl [HΦ]
    · iexact HΦ
    · iexact Hn
  imodintro
  iexact HΨ

end Checks

end NodeInvariants
end NoStepIndex
