/-! # Sets of names

`NSet Nm`, the sets of names as predicates, with the operations and the extensional facts by
which the invariant library splits and reassembles masks (`Registry.ownE`) and domains
(`Registry.pend`). `NSet.Infinite`, a member outside every finite list, is the freshness
hypothesis of allocation in a namespace. -/

namespace NoStepIndex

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

/-- Extensionality: two sets with the same members are equal. -/
theorem ext {S T : NSet Nm} (h : ∀ k, S k ↔ T k) : S = T :=
  funext fun k => propext (h k)

theorem union_comm (S T : NSet Nm) : union S T = union T S :=
  ext fun _ => Or.comm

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

theorem Disjoint.symm {S T : NSet Nm} (h : Disjoint S T) : Disjoint T S :=
  fun k hT hS => h k hS hT

theorem disjoint_diff_left {S T : NSet Nm} : Disjoint (diff S T) T :=
  fun _ h₁ h₂ => h₁.2 h₂

theorem disjoint_diff_right {S T : NSet Nm} : Disjoint T (diff S T) :=
  disjoint_diff_left.symm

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

theorem union_empty (S : NSet Nm) : union S empty = S :=
  ext fun _ => ⟨fun h => h.elim id False.elim, Or.inl⟩

theorem disjoint_empty (S : NSet Nm) : Disjoint S empty :=
  fun _ _ h => h

/-- The empty set is included in every set. -/
theorem empty_subset (S : NSet Nm) : Subset empty S :=
  fun _ h => h.elim

/-! ## Infinite sets -/

/-- The set `N` has a member outside every finite list. This is the freshness hypothesis of
allocation in a namespace: a fresh name is found in `N` whatever names are already taken. -/
def Infinite (N : NSet Nm) : Prop := ∀ l : List Nm, ∃ k, k ∉ l ∧ N k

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
  · show (2 * i : Nat) % 2 = 0
    omega

end NSet
end NoStepIndex
