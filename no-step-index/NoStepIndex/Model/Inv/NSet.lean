module

public import NoStepIndex.Model.Inv.Registry

/-! # Small lemmas on sets of names

`NSet Nm` is `Nm → Prop` (`Model/Inv/Registry.lean`). This file collects the extensional facts about
`NSet.union`, `NSet.diff`, `NSet.single`, `NSet.univ`, `NSet.Disjoint` and `NSet.Subset` that the
invariant library uses to split and reassemble masks (`Registry.ownE`) and domains
(`Registry.pend`), and the infinite sets (`NSet.Infinite`: a member outside every finite list),
the freshness hypothesis of allocation in a namespace, with the infinite sets of natural numbers
that the namespaces of the tower use (`NSet.infinite_univ`, `NSet.infinite_even`,
`NSet.infinite_odd`). -/

@[expose] public noncomputable section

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

/-- Every set is included in the whole domain. -/
theorem subset_univ (S : NSet Nm) : Subset S univ :=
  fun _ _ => trivial

/-- The empty set is disjoint from every set. -/
theorem disjoint_empty_left (S : NSet Nm) : Disjoint empty S :=
  fun _ h _ => h

/-! ## Infinite sets -/

/-- The set `N` has a member outside every finite list. This is the freshness hypothesis of
allocation in a namespace: a fresh name is found in `N` whatever names are already taken. -/
def Infinite (N : NSet Nm) : Prop := ∀ l : List Nm, ∃ k, k ∉ l ∧ N k

/-- A set that contains an infinite set is infinite. -/
theorem Infinite.mono {S T : NSet Nm} (h : Subset S T) (hS : S.Infinite) : T.Infinite :=
  fun l => let ⟨k, hk, hSk⟩ := hS l; ⟨k, hk, h k hSk⟩

/-- A union is infinite if its left part is. -/
theorem Infinite.union_left {S T : NSet Nm} (hS : S.Infinite) : (union S T).Infinite :=
  hS.mono (subset_union_left S T)

/-- A union is infinite if its right part is. -/
theorem Infinite.union_right {S T : NSet Nm} (hT : T.Infinite) : (union S T).Infinite :=
  hT.mono (subset_union_right S T)

/-- The natural numbers (the local names of the invariants of the tower, `Name := Nat`) are
infinite: every finite list misses some number. -/
theorem infinite_univ : (univ : NSet Nat).Infinite := fun l => by
  refine ⟨l.foldr (· + ·) 0 + 1, fun h => ?_, trivial⟩
  have key : ∀ l : List Nat, ∀ i ∈ l, i ≤ l.foldr (· + ·) 0 := by
    intro l
    induction l with
    | nil => exact fun _ h => nomatch h
    | cons j l ih =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih i hi) (Nat.le_add_left _ _)
  exact Nat.not_succ_le_self _ (key l _ h)

/-- The even natural numbers are infinite (`infinite_univ` for the halves). -/
theorem infinite_even : NSet.Infinite fun i : Nat => i % 2 = 0 := fun l => by
  obtain ⟨i, hi, -⟩ := infinite_univ (l.map (· / 2))
  refine ⟨2 * i, fun h => hi (List.mem_map.2 ⟨2 * i, h, ?_⟩), ?_⟩
  · show (2 * i : Nat) / 2 = i
    omega
  · change (2 * i : Nat) % 2 = 0
    omega

/-- The odd natural numbers are infinite (`infinite_univ` for the halves). -/
theorem infinite_odd : NSet.Infinite fun i : Nat => i % 2 = 1 := fun l => by
  obtain ⟨i, hi, -⟩ := infinite_univ (l.map (· / 2))
  refine ⟨2 * i + 1, fun h => hi (List.mem_map.2 ⟨2 * i + 1, h, ?_⟩), ?_⟩
  · show (2 * i + 1 : Nat) / 2 = i
    omega
  · change (2 * i + 1 : Nat) % 2 = 1
    omega

end NSet
end NoStepIndex

end
