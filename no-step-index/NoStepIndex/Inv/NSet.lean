/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Inv.Registry

/-! # Small lemmas on sets of names

`NSet Nm` is `Nm → Prop` (`Inv/Registry.lean`). This file collects the extensional facts about
`NSet.union`, `NSet.diff`, `NSet.single`, `NSet.Disjoint` and `NSet.Subset` that the invariant
library uses to split and reassemble masks (`Registry.ownE`) and domains (`Registry.pend`). -/

@[expose] public section

namespace NoStepIndex
namespace NSet
variable {Nm : Type _}

/-- Extensionality: two sets with the same members are equal. -/
theorem ext {S T : NSet Nm} (h : ∀ k, S k ↔ T k) : S = T :=
  funext fun k => propext (h k)

theorem union_comm (S T : NSet Nm) : union S T = union T S :=
  ext fun _ => Or.comm

theorem union_assoc (S T U : NSet Nm) : union (union S T) U = union S (union T U) :=
  ext fun _ => or_assoc

/-- Removing `T ⊆ S` from `S` and adding it back gives `S`. -/
theorem diff_union_of_subset {S T : NSet Nm} (h : Subset T S) : union (diff S T) T = S :=
  ext fun k => ⟨fun h' => h'.elim And.left (h k), fun hS => by
    by_cases hT : T k
    · exact Or.inr hT
    · exact Or.inl ⟨hS, hT⟩⟩

/-- A domain is the union of a subdomain and the rest. -/
theorem union_diff_of_subset {S S' : NSet Nm} (h : NSet.Subset S S') :
    NSet.union S (NSet.diff S' S) = S' :=
  (NSet.union_comm _ _).trans (NSet.diff_union_of_subset h)

/-- Adding a set disjoint from `S` to `S` and removing it again gives `S`. -/
theorem union_diff_cancel_right {S T : NSet Nm} (h : Disjoint S T) : diff (union S T) T = S :=
  ext fun k => ⟨fun ⟨h₁, h₂⟩ => h₁.resolve_right h₂, fun hS => ⟨Or.inl hS, h k hS⟩⟩

theorem Disjoint.symm {S T : NSet Nm} (h : Disjoint S T) : Disjoint T S :=
  fun k hT hS => h k hS hT

theorem disjoint_diff_left {S T : NSet Nm} : Disjoint (diff S T) T :=
  fun _ h₁ h₂ => h₁.2 h₂

theorem disjoint_diff_right {S T : NSet Nm} : Disjoint T (diff S T) :=
  disjoint_diff_left.symm

theorem Disjoint.union_left {S T U : NSet Nm} (h₁ : Disjoint S U) (h₂ : Disjoint T U) :
    Disjoint (union S T) U :=
  fun k h h' => h.elim (h₁ k · h') (h₂ k · h')

theorem Disjoint.union_right {S T U : NSet Nm} (h₁ : Disjoint S T) (h₂ : Disjoint S U) :
    Disjoint S (union T U) :=
  (Disjoint.union_left h₁.symm h₂.symm).symm

theorem Disjoint.mono_left {S S' T : NSet Nm} (h : Disjoint S T) (h' : Subset S' S) :
    Disjoint S' T :=
  fun k hS hT => h k (h' k hS) hT

theorem Disjoint.mono_right {S T T' : NSet Nm} (h : Disjoint S T) (h' : Subset T' T) :
    Disjoint S T' :=
  fun k hS hT => h k hS (h' k hT)

theorem not_disjoint_single (k : Nm) : ¬ Disjoint (single k) (single k) :=
  fun h => h k rfl rfl

theorem Subset.refl (S : NSet Nm) : Subset S S :=
  fun _ => id

theorem Subset.trans {S T U : NSet Nm} (h₁ : Subset S T) (h₂ : Subset T U) : Subset S U :=
  fun k h => h₂ k (h₁ k h)

theorem single_subset {S : NSet Nm} {k : Nm} (h : S k) : Subset (single k) S :=
  fun _ h' => h' ▸ h

theorem diff_subset (S T : NSet Nm) : Subset (diff S T) S :=
  fun _ h => h.1

/-- A set contained in a mask and disjoint from another set is in their difference. -/
theorem subset_diff_of_disjoint {Nm : Type _} {X Y Z : NSet Nm} (hXY : NSet.Subset X Y)
    (hXZ : NSet.Disjoint X Z) : NSet.Subset X (NSet.diff Y Z) :=
  fun k hk => ⟨hXY k hk, hXZ k hk⟩

theorem subset_union_left (S T : NSet Nm) : Subset S (union S T) :=
  fun _ => Or.inl

theorem subset_union_right (S T : NSet Nm) : Subset T (union S T) :=
  fun _ => Or.inr

/-- `diff S (union T U) = diff (diff S T) U`. -/
theorem diff_diff (S T U : NSet Nm) : diff (diff S T) U = diff S (union T U) :=
  ext fun _ => ⟨fun ⟨⟨h, h₁⟩, h₂⟩ => ⟨h, fun h' => h'.elim h₁ h₂⟩,
    fun ⟨h, h'⟩ => ⟨⟨h, fun h₁ => h' (Or.inl h₁)⟩, fun h₂ => h' (Or.inr h₂)⟩⟩

theorem union_empty (S : NSet Nm) : union S empty = S :=
  ext fun _ => ⟨fun h => h.elim id False.elim, Or.inl⟩

theorem disjoint_empty (S : NSet Nm) : Disjoint S empty :=
  fun _ _ h => h

/-- The empty set is a left unit of union. -/
theorem empty_union (S : NSet Nm) : union empty S = S :=
  ext fun _ => ⟨fun h => h.elim False.elim id, Or.inr⟩

/-- The empty set is included in every set. -/
theorem empty_subset (S : NSet Nm) : Subset empty S :=
  fun _ h => h.elim

/-- The empty set is disjoint from every set. -/
theorem disjoint_empty_left (S : NSet Nm) : Disjoint empty S :=
  fun _ h _ => h

end NSet
end NoStepIndex
