/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.BI
public import Lantana.Model.Obligations.Forest

/-! # The authoritative maps of the obligation forest

The pure relations between a parent map and the authoritative maps of the ghost state of the
forest: the map of children tabulates the children of the threads of the pool and of the nodes
(`KidsMap`), the map of statuses has the pool as its domain (`StatusMap`), and the map of bills
holds a superset of the children of every thread (`BillMap`); with their changes under the shape
changes of the forest. Then big operators over the children of a parent and the nodes of a
thread. See `docs/model.md`, §2.

## Main statements
`KidsMap.alloc_thread`, `KidsMap.alloc_obl`, `KidsMap.discharge`, `KidsMap.move`,
`StatusMap.alloc`, `BillMap.insert_kid_thread`, `Forest.bigSepS_kids`, `Forest.bigSepS_owned` -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.Std LawfulPartialMap

/-! ## The types of the maps -/

/-- The status of a thread in the status map of the forest. -/
inductive ThreadStatus where
  /-- The thread runs. -/
  | running
  /-- The thread has terminated. -/
  | done
  deriving DecidableEq

/-- Finite maps from parents (the map of children of the forest). -/
abbrev ParentMap (V : Type _) := Std.ExtTreeMap Parent V compare

/-! ## The authoritative maps, pure part -/

namespace Forest

/-- The parents with an entry in the children map: the threads of the pool and the nodes. -/
def keyed (tc : Nat) (Par : OblMap Parent) : Parent → Bool
  | .thread i => decide (i < tc)
  | .obl x => (get? Par x).isSome

/-- A thread has an entry exactly when it is in the pool. -/
@[simp] theorem keyed_thread {tc : Nat} {Par : OblMap Parent} {i : ThreadId} :
    keyed tc Par (.thread i) = decide (i < tc) := rfl

/-- An obligation has an entry exactly when it is a node. -/
@[simp] theorem keyed_obl {tc : Nat} {Par : OblMap Parent} {x : OblId} :
    keyed tc Par (.obl x) = (get? Par x).isSome := rfl

/-- The entries depend only on the domain of the parent map. -/
theorem keyed_congr {tc : Nat} {Par Par' : OblMap Parent}
    (h : ∀ x, (get? Par' x).isSome = (get? Par x).isSome) (p : Parent) :
    keyed tc Par' p = keyed tc Par p := by
  cases p <;> simp [h]

/-- Removing an id that is not in a set leaves the set. -/
theorem diff_singleton_of_not_mem {s : OblIds} {k : OblId} (h : k ∉ s) : s \ {k} = s :=
  LawfulSet.ext fun x => by
    rw [LawfulSet.mem_diff, LawfulSet.mem_singleton]
    exact ⟨And.left, fun hx => ⟨hx, fun e => h (e ▸ hx)⟩⟩

end Forest

/-- The authoritative children map `M` tabulates the children `Forest.kids Par p` of the threads
of the pool and of the nodes. -/
def KidsMap (tc : Nat) (Par : OblMap Parent) (M : ParentMap OblIds) : Prop :=
  ∀ p, get? M p = if Forest.keyed tc Par p then some (Forest.kids Par p) else none

namespace KidsMap

variable {tc : Nat} {Par : OblMap Parent} {M : ParentMap OblIds}

open Forest

private theorem ite_true_eq {α : Type _} {a b : α} : (if true = true then a else b) = a := rfl

/-- No thread and no node: the empty map of children. -/
theorem empty : KidsMap 0 ∅ ∅ := fun p => by
  cases p <;> simp [get?_empty]

/-- An entry of the map of children is a parent with an entry, and its children. -/
theorem lookup (h : KidsMap tc Par M) {p : Parent} {K : OblIds} (hp : get? M p = some K) :
    keyed tc Par p = true ∧ kids Par p = K := by
  rw [h p] at hp
  split at hp
  · rename_i hk
    cases hp
    exact ⟨hk, rfl⟩
  · cases hp

/-- A thread with an entry is in the pool. -/
theorem thread_lt (h : KidsMap tc Par M) {i : ThreadId} {K : OblIds}
    (hp : get? M (.thread i) = some K) : i < tc := by
  have := (h.lookup hp).1
  simpa using this

/-- An obligation with an entry is a node. -/
theorem obl_isSome (h : KidsMap tc Par M) {q : OblId} {K : OblIds}
    (hp : get? M (.obl q) = some K) : (get? Par q).isSome := by
  have := (h.lookup hp).1
  simpa using this

/-- The next thread has no entry yet. -/
theorem none_thread (h : KidsMap tc Par M) : get? M (.thread tc) = none := by
  rw [h]
  simp

/-- A new thread enters with no children. -/
theorem alloc_thread (h : KidsMap tc Par M) {Ω : Obligations} (wf : ForestWf Ω tc Par) :
    KidsMap (tc + 1) Par (insert M (.thread tc) ∅) := by
  intro q
  by_cases hq : Parent.thread tc = q
  · subst hq
    rw [get?_insert_eq rfl, wf.kids_thread_of_le (Nat.le_refl tc)]
    simp
  · rw [get?_insert_ne hq, h q]
    cases q with
    | thread j =>
      have hj : j ≠ tc := fun e => hq (e ▸ rfl)
      by_cases hjt : j < tc
      · simp [hjt, Nat.lt_succ_of_lt hjt]
      · have hjt' : ¬j < tc + 1 := fun h' => hjt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h') hj)
        simp [hjt, hjt']
    | obl x => rfl

/-- A new node `k` below `p` enters the children of `p`, and has no children. -/
theorem alloc_obl (h : KidsMap tc Par M) {Ω : Obligations} (wf : ForestWf Ω tc Par) {k : OblId}
    {p : Parent} {K : OblIds} (hk : get? Par k = none) (hpK : get? M p = some K) :
    KidsMap tc (insert Par k p) (insert (insert M p ({k} ∪ K)) (.obl k) ∅) := by
  obtain ⟨hkey, hkids⟩ := h.lookup hpK
  have hpk : p ≠ .obl k := by
    rintro rfl
    simp [hk] at hkey
  have hdom : ∀ q, q ≠ .obl k → keyed tc (insert Par k p) q = keyed tc Par q := by
    intro q hq
    cases q with
    | thread j => rfl
    | obl x =>
      have hkx : k ≠ x := fun e => hq (e ▸ rfl)
      simp [get?_insert_ne hkx]
  have hkq : ∀ q, k ∉ kids Par q := fun q hq => by
    rw [mem_kids, hk] at hq
    cases hq
  intro q
  by_cases hq : Parent.obl k = q
  · subst hq
    have hkey' : keyed tc (insert Par k p) (.obl k) = true := by simp [get?_insert_eq]
    rw [get?_insert_eq rfl, hkey', ite_true_eq, kids_insert_ne hpk, wf.kids_obl_of_none hk,
      diff_singleton_of_not_mem LawfulSet.mem_empty]
  · rw [get?_insert_ne hq]
    by_cases hpq : p = q
    · subst hpq
      rw [get?_insert_eq rfl, hdom p hpk, hkey, ite_true_eq, kids_insert_self, hkids]
    · rw [get?_insert_ne hpq, h q, hdom q (Ne.symm hq), kids_insert_ne hpq,
        diff_singleton_of_not_mem (hkq q)]

/-- A childless node `k` leaves the forest and the children of its parent `p`. -/
theorem discharge (h : KidsMap tc Par M) {k : OblId} {p : Parent} {K : OblIds}
    (hk : get? Par k = some p) (hkk : kids Par (.obl k) = ∅) (hpK : get? M p = some K) :
    KidsMap tc (delete Par k) (insert (delete M (.obl k)) p (K \ {k})) := by
  obtain ⟨hkey, hkids⟩ := h.lookup hpK
  have hpk : p ≠ .obl k := by
    rintro rfl
    have hmem : k ∈ kids Par (.obl k) := mem_kids.2 hk
    rw [hkk] at hmem
    exact LawfulSet.mem_empty hmem
  have hdom : ∀ q, q ≠ .obl k → keyed tc (delete Par k) q = keyed tc Par q := by
    intro q hq
    cases q with
    | thread j => rfl
    | obl x =>
      have hkx : k ≠ x := fun e => hq (e ▸ rfl)
      simp [get?_delete_ne hkx]
  have hkq : ∀ q, q ≠ p → k ∉ kids Par q := fun q hq hkq => by
    rw [mem_kids, hk] at hkq
    cases hkq
    exact hq rfl
  intro q
  by_cases hpq : p = q
  · subst hpq
    rw [get?_insert_eq rfl, hdom p hpk, hkey, ite_true_eq, kids_delete, hkids]
  · rw [get?_insert_ne hpq]
    by_cases hq : Parent.obl k = q
    · subst hq
      rw [get?_delete_eq rfl]
      simp [get?_delete_eq]
    · rw [get?_delete_ne hq, h q, hdom q (Ne.symm hq), kids_delete,
        diff_singleton_of_not_mem (hkq q (Ne.symm hpq))]

/-- The node `k` moves from `p₁` to `p₂`. -/
theorem move (h : KidsMap tc Par M) {k : OblId} {p₁ p₂ : Parent} {K₁ K₂ : OblIds}
    (hk : get? Par k = some p₁) (hp₁ : get? M p₁ = some K₁) (hp₂ : get? M p₂ = some K₂) :
    KidsMap tc (insert Par k p₂) (insert (insert M p₁ (K₁ \ {k})) p₂ ({k} ∪ K₂)) := by
  obtain ⟨hkey₁, hkids₁⟩ := h.lookup hp₁
  obtain ⟨hkey₂, hkids₂⟩ := h.lookup hp₂
  have hdom : ∀ q, keyed tc (insert Par k p₂) q = keyed tc Par q := by
    refine keyed_congr fun x => ?_
    by_cases hkx : k = x
    · subst hkx
      simp [get?_insert_eq, hk]
    · rw [get?_insert_ne hkx]
  have hkq : ∀ q, q ≠ p₁ → k ∉ kids Par q := fun q hq hkq => by
    rw [mem_kids, hk] at hkq
    cases hkq
    exact hq rfl
  intro q
  by_cases hq₂ : p₂ = q
  · subst hq₂
    rw [get?_insert_eq rfl, hdom, hkey₂, ite_true_eq, kids_insert_self, hkids₂]
  · rw [get?_insert_ne hq₂]
    by_cases hq₁ : p₁ = q
    · subst hq₁
      rw [get?_insert_eq rfl, hdom, hkey₁, ite_true_eq, kids_insert_ne hq₂, hkids₁]
    · rw [get?_insert_ne hq₁, h q, hdom, kids_insert_ne hq₂,
        diff_singleton_of_not_mem (hkq q (Ne.symm hq₁))]

end KidsMap

/-- The domain of the authoritative status map is the pool. -/
def StatusMap (tc : Nat) (T : ThreadMap ThreadStatus) : Prop :=
  ∀ i, (get? T i).isSome ↔ i < tc

namespace StatusMap

variable {tc : Nat} {T : ThreadMap ThreadStatus}

/-- No thread: the empty map of statuses. -/
theorem empty : StatusMap 0 ∅ := fun i => by
  simp [get?_empty]

/-- A thread with a status is in the pool. -/
theorem lt (h : StatusMap tc T) {i : ThreadId} {s : ThreadStatus} (hi : get? T i = some s) :
    i < tc :=
  (h i).1 (by simp [hi])

/-- The next thread has no status yet. -/
theorem none (h : StatusMap tc T) : get? T tc = none := by
  cases e : get? T tc with
  | none => rfl
  | some s => exact absurd (h.lt e) (Nat.lt_irrefl tc)

/-- A new thread enters with a status. -/
theorem alloc (h : StatusMap tc T) (s : ThreadStatus) : StatusMap (tc + 1) (insert T tc s) :=
  fun i => by
    by_cases hi : tc = i
    · subst hi
      simp [get?_insert_eq]
    · rw [get?_insert_ne hi, h i]
      have hi' : i ≠ tc := fun e => hi e.symm
      exact ⟨Nat.lt_succ_of_lt, fun h' => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h') hi'⟩

/-- The status of a thread of the pool changes. -/
theorem update (h : StatusMap tc T) {i : ThreadId} (s : ThreadStatus) (hi : i < tc) :
    StatusMap tc (insert T i s) := fun j => by
  by_cases hij : i = j
  · subst hij
    simp [get?_insert_eq, hi]
  · rw [get?_insert_ne hij, h j]

end StatusMap

/-- The authoritative bill map `C` has an entry for each thread of the pool, which contains the
children of the thread in `Par`. -/
def BillMap (tc : Nat) (Par : OblMap Parent) (C : ThreadMap OblIds) : Prop :=
  (∀ i, (get? C i).isSome ↔ i < tc) ∧
    ∀ i D, get? C i = some D → Forest.kids Par (.thread i) ⊆ D

namespace BillMap

variable {tc : Nat} {Par : OblMap Parent} {C : ThreadMap OblIds}

open Forest LawfulSet

/-- No thread: the empty map of bills. -/
theorem empty : BillMap 0 ∅ ∅ :=
  ⟨fun i => by simp [get?_empty], fun i D h => by simp [get?_empty] at h⟩

/-- The bill of a thread holds its children. -/
theorem lookup (h : BillMap tc Par C) {i : ThreadId} {D : OblIds} (hi : get? C i = some D) :
    kids Par (.thread i) ⊆ D :=
  h.2 i D hi

/-- The next thread has no bill yet. -/
theorem none (h : BillMap tc Par C) : get? C tc = none := by
  cases e : get? C tc with
  | none => rfl
  | some D => exact absurd ((h.1 tc).1 (by simp [e])) (Nat.lt_irrefl tc)

/-- The bills still hold the children of the threads when these shrink. -/
theorem mono {Par' : OblMap Parent} (h : BillMap tc Par C)
    (hP : ∀ j, kids Par' (.thread j) ⊆ kids Par (.thread j)) : BillMap tc Par' C :=
  ⟨h.1, fun j D hj => subset_trans (hP j) (h.2 j D hj)⟩

/-- The bill of a thread changes to another superset of its children. -/
theorem update (h : BillMap tc Par C) {i : ThreadId} {D D' : OblIds} (hi : get? C i = some D)
    (hD' : kids Par (.thread i) ⊆ D') : BillMap tc Par (insert C i D') := by
  refine ⟨fun j => ?_, fun j D'' hj => ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [get?_insert_eq rfl, ← h.1 i, hi]
      rfl
    · rw [get?_insert_ne hij]
      exact h.1 j
  · by_cases hij : i = j
    · subst hij
      rw [get?_insert_eq rfl] at hj
      cases hj
      exact hD'
    · rw [get?_insert_ne hij] at hj
      exact h.2 j D'' hj

/-- A new thread enters with an empty bill. -/
theorem alloc_thread (h : BillMap tc Par C) {Ω : Obligations} (wf : ForestWf Ω tc Par) :
    BillMap (tc + 1) Par (insert C tc ∅) := by
  refine ⟨fun j => ?_, fun j D hj => ?_⟩
  · by_cases hj : tc = j
    · subst hj
      simp [get?_insert_eq]
    · rw [get?_insert_ne hj, h.1 j]
      have hj' : j ≠ tc := fun e => hj e.symm
      exact ⟨Nat.lt_succ_of_lt, fun h' => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h') hj'⟩
  · by_cases hjt : tc = j
    · subst hjt
      rw [get?_insert_eq rfl] at hj
      cases hj
      rw [wf.kids_thread_of_le (Nat.le_refl tc)]
    · rw [get?_insert_ne hjt] at hj
      exact h.2 j D hj

/-- A new node below a parent that is not a thread leaves the bills. -/
theorem insert_kid (h : BillMap tc Par C) {k : OblId} {p : Parent}
    (hp : ∀ j, p ≠ .thread j) : BillMap tc (insert Par k p) C :=
  h.mono fun j => by
    rw [kids_insert_ne (hp j)]
    exact diff_subset_left

/-- A new node below thread `i` enters the bill of `i`. -/
theorem insert_kid_thread (h : BillMap tc Par C) {k : OblId} {i : ThreadId} {D : OblIds}
    (hi : get? C i = some D) : BillMap tc (insert Par k (.thread i)) (insert C i ({k} ∪ D)) := by
  have hD : kids (insert Par k (.thread i)) (.thread i) ⊆ {k} ∪ D := by
    rw [kids_insert_self]
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_union.mpr (.inl hx)
    · exact mem_union.mpr (.inr (h.2 i D hi x hx))
  refine ⟨(h.update hi (subset_trans (h.2 i D hi) union_subset_right)).1, fun j D' hj => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [get?_insert_eq rfl] at hj
    cases hj
    exact hD
  · rw [get?_insert_ne hij] at hj
    have hne : Parent.thread i ≠ .thread j := fun e => hij (Parent.thread.inj e)
    rw [kids_insert_ne hne]
    exact subset_trans diff_subset_left (h.2 j D' hj)

end BillMap

/-! ## Big operators over the forest -/

section BigOp

variable {PROP : Type _} [BI PROP]

/-- A big separating conjunction over the keys of a filtered map is one over the map. -/
theorem bigSepS_dom_filter {V : Type _} (m : OblMap V) (φ : OblId → V → Bool)
    (Φ : OblId → PROP) :
    ([∗set] x ∈ (FiniteMap.dom_set (PartialMap.filter φ m) : OblIds), Φ x) ⊣⊢
      [∗map] x ↦ v ∈ m, if φ x v then Φ x else emp := by
  refine BigSepM.bigSepM_dom.symm.trans ?_
  rw [BigSepM.bigSepM_filter_cond]
  exact .rfl

/-- A big separating conjunction over the children of `p` is one over the parent map. -/
theorem Forest.bigSepS_kids (Par : OblMap Parent) (p : Parent) (Φ : OblId → PROP) :
    ([∗set] x ∈ Forest.kids Par p, Φ x) ⊣⊢
      [∗map] x ↦ q ∈ Par, if decide (q = p) then Φ x else emp :=
  bigSepS_dom_filter Par _ Φ

/-- A big separating conjunction over the nodes owned by `i` is one over the parent map. -/
theorem Forest.bigSepS_owned (Ω : Obligations) (Par : OblMap Parent) (i : ThreadId)
    (Φ : OblId → PROP) :
    ([∗set] x ∈ Forest.owned Ω Par i, Φ x) ⊣⊢
      [∗map] x ↦ _q ∈ Par, if decide (Ω.ownerOf x = some i) then Φ x else emp :=
  bigSepS_dom_filter Par _ Φ

/-- A big separating conjunction over a set of nodes but `k` is one over the parent map
without `k`. -/
theorem bigSepS_diff_delete (Par : OblMap Parent) (S : OblIds) (k : OblId)
    (hS : ∀ x, x ∈ S → (get? Par x).isSome) (Φ : OblId → PROP) :
    ([∗set] x ∈ S \ {k}, Φ x) ⊣⊢
      [∗map] x ↦ _q ∈ delete Par k, if decide (x ∈ S) then Φ x else emp := by
  have heq : (FiniteMap.dom_set (PartialMap.filter (fun x (_ : Parent) => decide (x ∈ S))
      (delete Par k)) : OblIds) = S \ {k} := LawfulSet.ext fun x => by
    rw [LawfulFiniteMap.mem_dom_set, get?_filter, LawfulSet.mem_diff, LawfulSet.mem_singleton]
    by_cases hkx : k = x
    · subst hkx
      simp [get?_delete_eq]
    · rw [get?_delete_ne hkx]
      have hne : x ≠ k := fun e => hkx e.symm
      by_cases hxS : x ∈ S
      · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hS x hxS)
        simp [hq, hxS, hne]
      · cases get? Par x <;> simp [hxS]
  rw [← heq]
  exact bigSepS_dom_filter _ _ Φ

end BigOp

/-- The empty set minus any set is empty. -/
theorem Forest.empty_diff (S : OblIds) : (∅ : OblIds) \ S = ∅ :=
  LawfulSet.ext fun x => by
    rw [LawfulSet.mem_diff]
    exact ⟨fun h => (LawfulSet.mem_empty h.1).elim, fun h => (LawfulSet.mem_empty h).elim⟩

end Lantana.Model
