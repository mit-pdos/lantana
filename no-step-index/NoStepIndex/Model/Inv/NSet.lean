module

public import Iris.Std.GenSets

/-! # Sets of names and of cells

`NSet α`, the sets of the masks and namespaces (of names) and of the domains (of cells), is the
package's own type because its elements are of any type (a cell of the tower is a rank and a
name) and its sets any predicate, such as the cells under a bound, where Iris-Lean's instances
hold sets of positives (`CoPset`) or finite sets (`ExtTreeSet`). Its operations are an instance
of Iris-Lean's interface of sets (`LawfulSet`), whose notation (`∈ ⊆ ∪ \ ∅ {k} ##`) and lemmas
the package uses, and freshness is Iris-Lean's `PredInfinite`; this file adds the set of all
elements, the full mask when its elements are names, and the facts that the interface lacks. -/

@[expose] public section

namespace NoStepIndex
open Iris.Std

/-- Sets of names or of cells, as predicates. A definition, not an abbreviation, so that the
instance of the interface of sets is on this type alone and not on every predicate type. -/
def NSet (Nm : Type _) := Nm → Prop

namespace NSet
variable {Nm : Type _}

instance instLawfulSet : LawfulSet (NSet Nm) Nm where
  mem S k := S k
  singleton k := fun k' => k' = k
  union S T := fun k => S k ∨ T k
  inter S T := fun k => S k ∧ T k
  sdiff S T := fun k => S k ∧ ¬ T k
  emptyCollection := fun _ => False
  ext h := funext fun k => propext (h k)
  mem_empty h := h
  mem_singleton := .rfl
  mem_union := .rfl
  mem_inter := .rfl
  mem_diff := .rfl

/-- The set of all elements: the full mask, when they are names. -/
def univ : NSet Nm := fun _ => True

theorem mem_univ (k : Nm) : k ∈ (univ : NSet Nm) :=
  trivial

theorem subset_univ (S : NSet Nm) : S ⊆ univ :=
  fun k _ => mem_univ k

/-- The set of all elements of an infinite type is infinite: the freshness hypothesis of
allocation in it. -/
theorem predInfinite_univ [InfiniteType Nm] : PredInfinite (· ∈ (univ : NSet Nm)) :=
  PredInfinite.true

theorem singleton_subset {S : NSet Nm} {k : Nm} (h : k ∈ S) : {k} ⊆ S :=
  fun _ h' => LawfulSet.mem_singleton.1 h' ▸ h

theorem subset_diff_of_disjoint {S T U : NSet Nm} (hST : S ⊆ T) (hSU : S ## U) : S ⊆ T \ U :=
  fun k hk => LawfulSet.mem_diff.2 ⟨hST k hk, fun hkU => hSU k ⟨hk, hkU⟩⟩

end NSet
end NoStepIndex

end
