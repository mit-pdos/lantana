module

public import NoStepIndex.Model.Inv.NSet
public import Iris.BI
public import Iris.ProofMode

/-! # The registry interface of the invariant library

The invariant library and the program logic are developed over any separation logic `PROP` with
a basic update and a registry: ghost state that registers invariant names with labels. A label
is raw data, read by a decoder `d : K → PROP` that is a parameter of world satisfaction and never
of the registry, so that a decoder can be defined afterwards, by a fixed point that mentions the
atoms. The model of the core is the tower (`Model/InvTower/Registry.lean`); the examples add the
flat world (`Examples/Model/Inv/Flat.lean`). -/

@[expose] public section

namespace NoStepIndex
open Iris BI

/-- A registry of invariant names `Nm` with labels `K` in the logic `PROP`. World satisfaction
holds `pend S A` with `A` the names registered so far, so registering a name is an update of
`pend` alone (`pend_alloc`); a name carries only labels it admits (`tag_admits`), so world
satisfaction over `S` reads its decoder only at the labels admitted by the names of `S`. -/
class Registry (PROP : Type _) [BI PROP] [BIUpdate PROP]
    (Nm : outParam (Type _)) (K : outParam (Type _)) where
  /-- `tag k c`: the name `k` is registered with the label `c`. -/
  tag : Nm → K → PROP
  /-- `admits k c`: the name `k` may be registered with the label `c`. -/
  admits : Nm → K → Prop
  /-- `ownE E`: the enabled tokens of the names in the mask `E`. -/
  ownE : NSet Nm → PROP
  /-- `ownD k`: the disabled token of the name `k`. -/
  ownD : Nm → PROP
  /-- `pend S A`: every name of the domain `S` outside `A` is still unregistered. -/
  pend : NSet Nm → NSet Nm → PROP
  tag_persistent (k : Nm) (c : K) : Persistent (tag k c)
  tag_agree {k : Nm} {c c' : K} : tag k c ∗ tag k c' ⊢ ⌜c = c'⌝
  tag_admits {k : Nm} {c : K} : tag k c ⊢ ⌜admits k c⌝
  ownE_union {E₁ E₂ : NSet Nm} :
    NSet.Disjoint E₁ E₂ → ownE (NSet.union E₁ E₂) ⊣⊢ ownE E₁ ∗ ownE E₂
  ownE_disjoint {E₁ E₂ : NSet Nm} : ownE E₁ ∗ ownE E₂ ⊢ ⌜NSet.Disjoint E₁ E₂⌝
  ownD_exclusive {k : Nm} : ownD k ∗ ownD k ⊢ False
  pend_congr {S A A' : NSet Nm} : (∀ k, S k → (A k ↔ A' k)) → pend S A ⊢ pend S A'
  /-- Domains compose, so a masked update over the names below a rank is reused over the names
  below a higher one. -/
  pend_union {S S' A : NSet Nm} :
    NSet.Disjoint S S' → pend (NSet.union S S') A ⊣⊢ pend S A ∗ pend S' A
  pend_tag {S A : NSet Nm} {k : Nm} {c : K} : S k → pend S A ∗ tag k c ⊢ ⌜A k⌝
  pend_alloc {S A : NSet Nm} {k : Nm} {c : K} : S k → ¬ A k → admits k c →
    pend S A ⊢ |==> (pend S (NSet.union A (NSet.single k)) ∗ tag k c ∗ ownD k)

attribute [instance] Registry.tag_persistent

end NoStepIndex

end
