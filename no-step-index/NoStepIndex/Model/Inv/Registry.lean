module

public import NoStepIndex.Model.Inv.NSet
public import Iris.BI
public import Iris.ProofMode

/-! # The registry interface of the invariant library

The invariant library and the program logic are developed over any separation logic `PROP` with
a basic update and a registry: ghost state that registers invariants in cells, each with a label.
A label is raw data, read by a decoder `d : K → PROP` that is a parameter of world satisfaction
and never of the registry, so that a decoder can be defined afterwards, by a fixed point that
mentions the atoms. A cell is guarded by a name: a mask is a set of names, and opening a cell takes
the enabled token of its name. The model of the core is the tower
(`Model/InvTower/Registry.lean`); the examples add the flat world (`Examples/Model/Inv/Flat.lean`).

A name may guard several cells (in the tower, the cells of one name at every rank), so that a mask
and a namespace say nothing of where an invariant is registered. This is sound as Iris's enabled
tokens are: world satisfaction keeps the enabled token of the name of every open cell, and the
token is exclusive, so at most one cell of a name is open at a time, and opening a cell whose name
is enabled finds it closed. -/

@[expose] public section

namespace NoStepIndex
open Iris BI

/-- A registry of invariants in the cells `Ce`, guarded by the names `Nm`, with labels `K` in the
logic `PROP`. World satisfaction holds `pend S A` with `A` the cells registered so far, so
registering a cell is an update of `pend` alone (`pend_alloc`); a cell carries only labels it
admits (`tag_admits`), so world satisfaction over the domain `S` reads its decoder only at the
labels admitted by the cells of `S`. The enabled tokens are those of names, the rest is of
cells. -/
class Registry (PROP : Type _) [BI PROP] [BIUpdate PROP]
    (Ce : outParam (Type _)) (Nm : outParam (Type _)) (K : outParam (Type _)) where
  /-- `name k`: the name that guards the cell `k`. -/
  name : Ce → Nm
  /-- `tag k c`: the cell `k` is registered with the label `c`. -/
  tag : Ce → K → PROP
  /-- `admits k c`: the cell `k` may be registered with the label `c`. -/
  admits : Ce → K → Prop
  /-- `ownE E`: the enabled tokens of the names in the mask `E`. -/
  ownE : NSet Nm → PROP
  /-- `ownD k`: the disabled token of the cell `k`. -/
  ownD : Ce → PROP
  /-- `pend S A`: every cell of the domain `S` outside `A` is still unregistered. -/
  pend : NSet Ce → NSet Ce → PROP
  tag_persistent (k : Ce) (c : K) : Persistent (tag k c)
  tag_agree {k : Ce} {c c' : K} : tag k c ∗ tag k c' ⊢ ⌜c = c'⌝
  tag_admits {k : Ce} {c : K} : tag k c ⊢ ⌜admits k c⌝
  ownE_union {E₁ E₂ : NSet Nm} : E₁ ## E₂ → ownE (E₁ ∪ E₂) ⊣⊢ ownE E₁ ∗ ownE E₂
  ownE_disjoint {E₁ E₂ : NSet Nm} : ownE E₁ ∗ ownE E₂ ⊢ ⌜E₁ ## E₂⌝
  ownD_exclusive {k : Ce} : ownD k ∗ ownD k ⊢ False
  pend_congr {S A A' : NSet Ce} : (∀ k ∈ S, k ∈ A ↔ k ∈ A') → pend S A ⊢ pend S A'
  /-- Domains compose, so a masked update over a domain is one over every larger domain. -/
  pend_union {S S' A : NSet Ce} : S ## S' → pend (S ∪ S') A ⊣⊢ pend S A ∗ pend S' A
  pend_tag {S A : NSet Ce} {k : Ce} {c : K} : k ∈ S → pend S A ∗ tag k c ⊢ ⌜k ∈ A⌝
  pend_alloc {S A : NSet Ce} {k : Ce} {c : K} : k ∈ S → k ∉ A → admits k c →
    pend S A ⊢ |==> (pend S (A ∪ {k}) ∗ tag k c ∗ ownD k)

attribute [instance] Registry.tag_persistent

end NoStepIndex

end
