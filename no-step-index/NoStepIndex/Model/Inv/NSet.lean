module

/-! # Sets of names

`NSet Nm`, the sets of names as predicates, with the operations and the extensional facts by
which the invariant library splits and reassembles masks (`Registry.ownE`) and domains
(`Registry.pend`). The type is the package's own: Iris-Lean's `CoPset` holds sets of positives,
while names here are of any type and a set is any predicate (the names below a rank, a
namespace). The freshness hypothesis of allocation in a namespace `N` is Iris-Lean's
`PredInfinite N`, a member outside every finite list. -/

@[expose] public section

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

theorem ext {S T : NSet Nm} (h : ∀ k, S k ↔ T k) : S = T :=
  funext fun k => propext (h k)

theorem union_comm (S T : NSet Nm) : union S T = union T S :=
  ext fun _ => Or.comm

theorem diff_union_of_subset {S T : NSet Nm} (h : Subset T S) : union (diff S T) T = S :=
  ext fun k => ⟨fun h' => h'.elim And.left (h k), fun hS => by
    by_cases hT : T k
    · exact Or.inr hT
    · exact Or.inl ⟨hS, hT⟩⟩

theorem union_diff_of_subset {S S' : NSet Nm} (h : Subset S S') : union S (diff S' S) = S' :=
  (union_comm _ _).trans (diff_union_of_subset h)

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

theorem subset_diff_of_disjoint {X Y Z : NSet Nm} (hXY : Subset X Y) (hXZ : Disjoint X Z) :
    Subset X (diff Y Z) :=
  fun k hk => ⟨hXY k hk, hXZ k hk⟩

theorem subset_union_left (S T : NSet Nm) : Subset S (union S T) :=
  fun _ => Or.inl

theorem union_empty (S : NSet Nm) : union S empty = S :=
  ext fun _ => ⟨fun h => h.elim id False.elim, Or.inl⟩

theorem disjoint_empty (S : NSet Nm) : Disjoint S empty :=
  fun _ _ h => h

theorem empty_subset (S : NSet Nm) : Subset empty S :=
  fun _ h => h.elim

end NSet
end NoStepIndex

end
