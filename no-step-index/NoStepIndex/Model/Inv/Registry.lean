module

public import Iris.BI
public import Iris.ProofMode

/-! # The registry interface of the invariant library

The invariant library (`WSat`, `FUpd`, `Invariants`) and the program logic on top of it are
developed over an arbitrary separation logic `PROP` that has a basic update and a *registry*:
ghost state that registers invariant names with *labels*. A label is raw data. Its meaning is
given by a *decoder* `d : K → PROP`, which is a parameter of world satisfaction and never of the
registry: neither the registry's atoms nor their laws mention it. That is what lets a decoder be
defined afterwards, by a fixed point that mentions the atoms
(`docs/positive-recursion-and-wp-inside-invariants.md`, §3).

World satisfaction is taken over a *domain* `S` of names. In the ordinal tower a domain is a cut
(`{(r, i) | r < b}`), and domains compose (`pend_union`), which is how a masked update over a
lower cut is reused over a higher one
(`docs/ordinal-semantic-levels-for-higher-order-separation-logic.md`, §4).

The interface has two models: the registry in the tower of ranks
(`NoStepIndex/Model/InvTower/Registry.lean`) and the registry on a flat world, with no ranks
(`NoStepIndex/Model/Inv/Flat.lean`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI

/-- Sets of names, as predicates. -/
abbrev NSet (Nm : Type _) := Nm → Prop

namespace NSet
variable {Nm : Type _}

/-- The empty set. -/
def empty : NSet Nm := fun _ => False
/-- The set of all names. -/
def univ : NSet Nm := fun _ => True
/-- The singleton `{k}`. -/
def single (k : Nm) : NSet Nm := fun k' => k' = k
/-- Union. -/
def union (S T : NSet Nm) : NSet Nm := fun k => S k ∨ T k
/-- Difference. -/
def diff (S T : NSet Nm) : NSet Nm := fun k => S k ∧ ¬ T k
/-- Disjointness. -/
def Disjoint (S T : NSet Nm) : Prop := ∀ k, S k → T k → False
/-- Inclusion. -/
def Subset (S T : NSet Nm) : Prop := ∀ k, S k → T k

end NSet

/-- A registry of invariant names `Nm` with labels `K` in the logic `PROP`.

* `tag k c`: name `k` is registered with label `c` (persistent; a name has one label).
* `ownE E`: the enabled tokens of the names in `E` (a mask).
* `ownD k`: the disabled token of `k`; whoever holds it has `k`'s body out.
* `pend S A`: every name of the domain `S` outside `A` is still unregistered. World satisfaction
  holds it with `A` the names registered so far, so a tag in `S` must be one of them
  (`pend_tag`), and registering a new name is an update of `pend` alone (`pend_alloc`).
* `admits k c`: `k` may be registered with `c` (in the tower: the ranks match). A registered
  name carries only a label it admits (`tag_admits`), so world satisfaction over a domain `S`
  reads its decoder only at the labels admitted by the names of `S`. -/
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
  ownE_empty : ⊢ ownE NSet.empty
  ownE_union {E₁ E₂ : NSet Nm} :
    NSet.Disjoint E₁ E₂ → ownE (NSet.union E₁ E₂) ⊣⊢ ownE E₁ ∗ ownE E₂
  ownE_disjoint {E₁ E₂ : NSet Nm} : ownE E₁ ∗ ownE E₂ ⊢ ⌜NSet.Disjoint E₁ E₂⌝
  ownD_exclusive {k : Nm} : ownD k ∗ ownD k ⊢ False
  pend_congr {S A A' : NSet Nm} : (∀ k, S k → (A k ↔ A' k)) → pend S A ⊢ pend S A'
  pend_union {S T A : NSet Nm} :
    NSet.Disjoint S T → pend (NSet.union S T) A ⊣⊢ pend S A ∗ pend T A
  pend_tag {S A : NSet Nm} {k : Nm} {c : K} : S k → pend S A ∗ tag k c ⊢ ⌜A k⌝
  pend_alloc {S A : NSet Nm} {k : Nm} {c : K} : S k → ¬ A k → admits k c →
    pend S A ⊢ |==> (pend S (NSet.union A (NSet.single k)) ∗ tag k c ∗ ownD k)

attribute [instance] Registry.tag_persistent

end NoStepIndex

end
