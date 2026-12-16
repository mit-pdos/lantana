/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Std.GenSetsInstances
public import Iris.Std.HeapInstances
public import Lantana.Init
public import Lantana.Prelude.NatMap
public import Lantana.Prelude.Ordinal

/-! # Identifiers: threads, obligations, fairness witnesses, parents

Shared by the language layer (thread ids are positions in the pool), the obligation model and
the obligation-forest interface; their sets and maps are the `NatSet` and `NatMap` of
`Lantana.Prelude.NatMap`.
-/

@[expose] public section

namespace Lantana

/-- Thread ids are positions in the thread pool. -/
abbrev ThreadId := Nat

/-- Obligation ids. -/
abbrev OblId := Nat

/-- Finite sets of obligation ids. -/
abbrev OblIds := NatSet

/-- Finite maps from obligation ids. -/
abbrev OblMap (V : Type _) := NatMap V

/-- Finite maps from thread ids. -/
abbrev ThreadMap (V : Type _) := NatMap V

/-- Ids of fairness witnesses. -/
abbrev FairWitId := Nat

/-- Finite sets of ids of fairness witnesses. -/
abbrev FairWitIds := NatSet

/-- Finite maps from ids of fairness witnesses. -/
abbrev FairWitMap (V : Type _) := NatMap V

/-! ## Sets and maps of obligations -/

open Iris.Std in
/-- `Std.ExtTreeSet.insert` as the union with a singleton. -/
theorem OblIds.insert_eq_singleton_union (K : OblIds) (k : OblId) : K.insert k = {k} ∪ K :=
  insert_eq_singleton_union_extTreeSet

theorem OblIds.mem_insert {K : OblIds} {k x : OblId} : x ∈ K.insert k ↔ x = k ∨ x ∈ K := by
  rw [Std.ExtTreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
  exact or_congr_left eq_comm

theorem OblIds.mem_erase {K : OblIds} {k x : OblId} : x ∈ K.erase k ↔ x ≠ k ∧ x ∈ K := by
  simp only [Std.ExtTreeSet.mem_erase, ne_eq, Std.LawfulEqCmp.compare_eq_iff_eq]
  exact and_congr_left fun _ => ⟨fun h e => h e.symm, fun h e => h e.symm⟩

open Iris.Std in
/-- The singleton without its element is empty. -/
theorem OblIds.erase_singleton (k : OblId) : ({k} : OblIds).erase k = ∅ :=
  LawfulSet.ext fun x => by
    rw [OblIds.mem_erase, LawfulSet.mem_singleton]
    exact ⟨fun ⟨h₁, h₂⟩ => absurd h₂ h₁, fun h => absurd h Std.ExtTreeSet.not_mem_empty⟩

/-- The empty set with one element inserted is a singleton. -/
theorem OblIds.insert_empty (k : OblId) : (∅ : OblIds).insert k = {k} := rfl

open Iris.Std in
/-- `Std.ExtTreeSet.erase` as a set difference. -/
theorem OblIds.erase_eq_diff (K : OblIds) (k : OblId) : K.erase k = K \ {k} :=
  LawfulSet.ext fun x => by
    rw [Std.ExtTreeSet.mem_erase, LawfulSet.mem_diff, LawfulSet.mem_singleton, Ne,
      Std.LawfulEqCmp.compare_eq_iff_eq]
    grind

open Iris.Std LawfulSet in
/-- A set of obligations is empty or has one of largest rank. -/
theorem OblIds.exists_max_rank (r : OblId → Fuel) (S : OblIds) :
    S = ∅ ∨ ∃ m, m ∈ S ∧ ∀ y, y ∈ S → r y ≤ r m := by
  induction S using FiniteSet.set_ind with
  | hemp => exact .inl rfl
  | hadd x X _ ih =>
    rw [insert_union]
    refine .inr ?_
    have hx : x ∈ ({x} ∪ X : OblIds) := mem_union.2 (.inl (mem_singleton.2 rfl))
    rcases ih with rfl | ⟨m, hm, hmax⟩
    · refine ⟨x, hx, fun y hy => ?_⟩
      rcases mem_union.1 hy with hy | hy
      · rw [mem_singleton.1 hy]
      · exact (mem_empty hy).elim
    · rcases Ordinals.Ordinal.le_total (r x) (r m) with h | h
      · refine ⟨m, mem_union.2 (.inr hm), fun y hy => ?_⟩
        rcases mem_union.1 hy with hy | hy
        · rw [mem_singleton.1 hy]
          exact h
        · exact hmax y hy
      · refine ⟨x, hx, fun y hy => ?_⟩
        rcases mem_union.1 hy with hy | hy
        · rw [mem_singleton.1 hy]
        · exact Ordinals.Ordinal.le_trans (hmax y hy) h

open Iris.Std LawfulSet in
/-- A nonempty set of obligations closed under children, with a rank that grows from parent to
child, has an obligation without children: one of largest rank. -/
theorem OblIds.exists_leaf {S : OblIds} {kids : OblId → OblIds} (r : OblId → Fuel)
    (hclosed : ∀ k, k ∈ S → kids k ⊆ S) (hr : ∀ k, k ∈ S → ∀ x, x ∈ kids k → r k < r x)
    (hS : S ≠ ∅) : ∃ x, x ∈ S ∧ kids x = ∅ := by
  rcases OblIds.exists_max_rank r S with h | ⟨m, hm, hmax⟩
  · exact (hS h).elim
  · refine ⟨m, hm, eq_empty_iff.2 fun x hx => ?_⟩
    exact Ordinals.Ordinal.not_le_of_lt (hr m hm x hx) (hmax x (hclosed m hm x hx))

open Iris.Std in
/-- `Std.ExtTreeMap.insert` is the partial-map insertion of Iris-Lean. -/
theorem OblMap.insert_eq {V : Type _} (F : OblMap V) (k : OblId) (v : V) :
    F.insert k v = PartialMap.insert F k v := by
  refine Std.ExtTreeMap.ext_getElem? fun k' => ?_
  change (F.insert k v)[k']? = (F.alter k fun _ => some v)[k']?
  rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_alter]

/-- The union of `Std.ExtTreeMap` is right-biased: `F ∪ G` takes the values of `G`. -/
theorem OblMap.union_insert {V : Type _} (F G : OblMap V) (k : OblId) (v : V) :
    F ∪ G.insert k v = (F ∪ G).insert k v :=
  Std.ExtTreeMap.union_insert_right_eq_insert_union (p := ⟨k, v⟩)

theorem OblMap.union_empty {V : Type _} (F : OblMap V) : F ∪ ∅ = F :=
  Std.ExtTreeMap.ext_getElem? fun k => by
    rw [Std.ExtTreeMap.getElem?_union, Std.ExtTreeMap.getElem?_empty]; rfl

theorem OblMap.empty_union {V : Type _} (F : OblMap V) : ∅ ∪ F = F :=
  Std.ExtTreeMap.ext_getElem? fun k => by
    rw [Std.ExtTreeMap.getElem?_union, Std.ExtTreeMap.getElem?_empty, Option.or_none]

/-- A parent in the obligation forest: a thread or an obligation. -/
inductive Parent where
  | thread (i : ThreadId)
  | obl (k : OblId)
  deriving DecidableEq

namespace Parent

/-- An injection into `Nat` (threads even, obligations odd), for the ordering below. -/
def toNat : Parent → Nat
  | .thread i => 2 * i
  | .obl k => 2 * k + 1

theorem toNat_injective : Function.Injective toNat := by
  intro p q h
  cases p <;> cases q <;> simp only [toNat] at h
  · exact congrArg Parent.thread (Nat.eq_of_mul_eq_mul_left Nat.two_pos h)
  · omega
  · omega
  · exact congrArg Parent.obl (Nat.eq_of_mul_eq_mul_left Nat.two_pos (Nat.add_right_cancel h))

/-- Parents are ordered through `toNat`, so that `Std.ExtTreeMap Parent · compare` is a lawful
finite map (the key type of the children ghost map). -/
instance : Ord Parent where
  compare p q := compare p.toNat q.toNat

theorem compare_def (p q : Parent) : compare p q = compare p.toNat q.toNat := rfl

instance : Std.TransOrd Parent where
  eq_swap := by
    intro a b
    rw [compare_def, compare_def]
    exact Std.OrientedOrd.eq_swap
  isLE_trans := by
    intro a b c
    rw [compare_def, compare_def, compare_def]
    exact Std.TransOrd.isLE_trans

instance : Std.LawfulEqOrd Parent where
  eq_of_compare h := toNat_injective (Std.LawfulEqOrd.eq_of_compare (α := Nat) h)
  compare_self := by
    intro a
    rw [compare_def]
    exact Std.ReflOrd.compare_self

example : Iris.Std.LawfulFiniteMap (Std.ExtTreeMap Parent · compare) Parent := inferInstance

end Parent

end Lantana
