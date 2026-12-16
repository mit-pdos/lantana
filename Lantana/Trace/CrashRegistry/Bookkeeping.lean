/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.OblForest

/-! # The bookkeeping of a crash registry

The records of a group as pure maps: the children of each node (`kidsOf`), the tags and the
parents of the promises (`tagsOf`, `promises`) and the threads with a node (`nodeThreads`).
`Wf` says that they describe one forest below the nodes of the members: it holds of a new group,
gives the side conditions of the rule that discharges a forest, and is kept by each operation.
See `docs/crash-registry.md`, §10. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Lantana.Model

namespace CrashRegistry

variable {Tag : Type}

/-- The recorded children of node `p`, `∅` if it has no record. -/
def kidsOf (C : ParentMap OblIds) (p : Parent) : OblIds := (get? C p).getD ∅

/-- The tags of the records. -/
def tagsOf (R : OblMap (Tag × Parent)) : OblMap Tag :=
  Iris.Std.PartialMap.map (fun x : Tag × Parent => x.1) R

/-- The registered promises. -/
def promises (R : OblMap (Tag × Parent)) : OblIds := FiniteMap.dom_set R

/-- The thread of a thread node. -/
def threadOf : Parent → Option ThreadId
  | .thread j => some j
  | .obl _ => none

/-- The promise of a promise node. -/
def oblOf : Parent → Option OblId
  | .thread _ => none
  | .obl k => some k

/-- The threads with a node: the thread keys of the children's records. -/
def nodeThreads (C : ParentMap OblIds) : List ThreadId :=
  ((FiniteMap.toList C).map Prod.fst).filterMap threadOf

/-- The records describe one forest below the nodes of the members: the recorded children and
the recorded parents agree, a node exists exactly for a member and for a registered promise, and
every registered promise is in the log with its tag. -/
structure Wf (js : List ThreadId) (R : OblMap (Tag × Parent)) (C : ParentMap OblIds)
    (l : List (OblId × Tag)) : Prop where
  parent_of_mem : ∀ p K k, get? C p = some K → k ∈ K → ∃ t, get? R k = some (t, p)
  mem_of_parent : ∀ k t p, get? R k = some (t, p) → ∃ K, get? C p = some K ∧ k ∈ K
  obl_iff : ∀ k, (∃ K, get? C (.obl k) = some K) ↔ ∃ x, get? R k = some x
  mem_of_thread : ∀ j K, get? C (.thread j) = some K → j ∈ js
  thread_of_mem : ∀ j, j ∈ js → ∃ K, get? C (.thread j) = some K
  mem_log : ∀ k t p, get? R k = some (t, p) → (k, t) ∈ l

/-- The children's records of a group's first members: no children. -/
def initKids (js : List ThreadId) : ParentMap OblIds :=
  js.foldr (fun j C => insert C (Parent.thread j) ∅) ∅

section Bookkeeping
variable {js : List ThreadId} {R : OblMap (Tag × Parent)} {C : ParentMap OblIds}
  {l : List (OblId × Tag)}

theorem kidsOf_of_get? {p : Parent} {K : OblIds} (h : get? C p = some K) : kidsOf C p = K := by
  simp [kidsOf, h]

theorem not_mem_kidsOf_of_get? {p : Parent} {k : OblId} (h : get? C p = none) :
    k ∉ kidsOf C p := by
  simp only [kidsOf, h, Option.getD_none]
  exact Std.ExtTreeSet.not_mem_empty

theorem mem_promises {k : OblId} : k ∈ promises R ↔ ∃ x, get? R k = some x := by
  unfold promises
  rw [LawfulFiniteMap.mem_dom_set, Option.isSome_iff_exists]

theorem mem_nodeThreads {j : ThreadId} :
    j ∈ nodeThreads C ↔ ∃ K, get? C (.thread j) = some K := by
  unfold nodeThreads
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hj⟩
    obtain ⟨⟨p', K⟩, hpK, rfl⟩ := List.mem_map.1 hp
    cases p' with
    | thread j' => cases hj; exact ⟨K, toList_get.1 hpK⟩
    | obl _ => cases hj
  · rintro ⟨K, hK⟩
    exact ⟨.thread j, List.mem_map.2 ⟨(.thread j, K), toList_get.2 hK, rfl⟩, rfl⟩

theorem nodeThreads_nodup : (nodeThreads C).Nodup := by
  unfold nodeThreads
  refine List.Nodup.filterMap ?_ (toList_noDupKeys (m := C))
  intro p p' j h h'
  cases p <;> cases p' <;> simp only [threadOf, Option.some.injEq, reduceCtorEq] at h h'
  subst h h'
  rfl

theorem get?_tagsOf {k : OblId} : get? (tagsOf R) k = (get? R k).map Prod.fst := by
  unfold tagsOf
  rw [LawfulPartialMap.get?_map]

theorem tagsOf_empty : tagsOf (∅ : OblMap (Tag × Parent)) = ∅ :=
  LawfulPartialMap.map_empty

theorem tagsOf_insert {k : OblId} {x : Tag × Parent} :
    tagsOf (insert R k x) = insert (tagsOf R) k x.1 :=
  LawfulPartialMap.map_insert

theorem tagsOf_delete {k : OblId} : tagsOf (delete R k) = delete (tagsOf R) k :=
  LawfulPartialMap.map_delete

/-- A record whose tag is unchanged leaves the tags unchanged. -/
theorem tagsOf_insert_of_get? {k : OblId} {t : Tag} {p p' : Parent}
    (h : get? R k = some (t, p)) : tagsOf (insert R k (t, p')) = tagsOf R := by
  rw [tagsOf_insert]
  apply equiv_iff_eq.mp
  intro i
  by_cases hi : k = i
  · subst hi
    rw [get?_insert_eq rfl, get?_tagsOf, h]
    rfl
  · rw [get?_insert_ne hi]

theorem get?_initKids_thread {j : ThreadId} (hj : j ∈ js) :
    get? (initKids js) (.thread j) = some ∅ := by
  induction js with
  | nil => cases hj
  | cons j' js ih =>
    simp only [initKids, List.foldr_cons] at ih ⊢
    by_cases hjj : j' = j
    · subst hjj; exact get?_insert_eq rfl
    · rw [get?_insert_ne (fun h => hjj (Parent.thread.inj h))]
      exact ih ((List.mem_cons.1 hj).resolve_left (Ne.symm hjj))

theorem get?_initKids_eq_some {p : Parent} {K : OblIds} (h : get? (initKids js) p = some K) :
    K = ∅ ∧ ∃ j, j ∈ js ∧ p = .thread j := by
  induction js with
  | nil => simp [initKids, get?_empty] at h
  | cons j' js ih =>
    simp only [initKids, List.foldr_cons] at ih h
    rw [get?_insert] at h
    split at h
    · rename_i hp
      cases h
      exact ⟨rfl, j', List.mem_cons_self, hp.symm⟩
    · obtain ⟨hK, j, hj, rfl⟩ := ih h
      exact ⟨hK, j, List.mem_cons_of_mem _ hj, rfl⟩

theorem get?_initKids_eq_none {p : Parent} (h : ∀ j, j ∈ js → p ≠ .thread j) :
    get? (initKids js) p = none := by
  cases hp : get? (initKids js) p with
  | none => rfl
  | some K =>
    obtain ⟨-, j, hj, rfl⟩ := get?_initKids_eq_some hp
    exact absurd rfl (h j hj)

/-- The records of a group with the members `js`, no promise and no log are well formed. -/
theorem Wf.init : Wf js (∅ : OblMap (Tag × Parent)) (initKids js) [] where
  parent_of_mem p K k hK hk := by
    obtain ⟨rfl, -⟩ := get?_initKids_eq_some hK
    exact absurd hk Std.ExtTreeSet.not_mem_empty
  mem_of_parent k t p h := by simp [get?_empty] at h
  obl_iff k := by
    rw [get?_initKids_eq_none (fun _ _ h => by cases h)]
    simp [get?_empty]
  mem_of_thread j K h := by
    obtain ⟨-, j', hj', h'⟩ := get?_initKids_eq_some h
    cases h'
    exact hj'
  thread_of_mem j hj := ⟨∅, get?_initKids_thread hj⟩
  mem_log k t p h := by simp [get?_empty] at h

/-! ### The side conditions of the forest rule -/

/-- The children of the thread nodes are registered promises. -/
theorem Wf.thread_kids_subset (hwf : Wf js R C l) :
    ∀ j, j ∈ nodeThreads C → kidsOf C (.thread j) ⊆ promises R := by
  intro j hj k hk
  obtain ⟨K, hK⟩ := mem_nodeThreads.1 hj
  rw [kidsOf_of_get? hK] at hk
  obtain ⟨t, ht⟩ := hwf.parent_of_mem _ K k hK hk
  exact mem_promises.2 ⟨_, ht⟩

/-- The children of the registered promises are registered promises. -/
theorem Wf.obl_kids_subset (hwf : Wf js R C l) :
    ∀ k, k ∈ promises R → kidsOf C (.obl k) ⊆ promises R := by
  intro k _ k' hk'
  cases hC : get? C (.obl k) with
  | none => exact absurd hk' (not_mem_kidsOf_of_get? hC)
  | some K =>
    rw [kidsOf_of_get? hC] at hk'
    obtain ⟨t, ht⟩ := hwf.parent_of_mem _ K k' hC hk'
    exact mem_promises.2 ⟨_, ht⟩

/-- Every registered promise is a child of a thread node or of a registered promise. -/
theorem Wf.covered (hwf : Wf js R C l) :
    ∀ x, x ∈ promises R → (∃ j, j ∈ nodeThreads C ∧ x ∈ kidsOf C (.thread j)) ∨
      ∃ k, k ∈ promises R ∧ x ∈ kidsOf C (.obl k) := by
  intro x hx
  obtain ⟨⟨t, p⟩, hxR⟩ := mem_promises.1 hx
  obtain ⟨K, hK, hxK⟩ := hwf.mem_of_parent x t p hxR
  cases p with
  | thread j =>
    exact .inl ⟨j, mem_nodeThreads.2 ⟨K, hK⟩, by rw [kidsOf_of_get? hK]; exact hxK⟩
  | obl q =>
    obtain ⟨y, hy⟩ := (hwf.obl_iff q).1 ⟨K, hK⟩
    exact .inr ⟨q, mem_promises.2 ⟨y, hy⟩, by rw [kidsOf_of_get? hK]; exact hxK⟩

/-- The threads with a node are the members. -/
theorem Wf.mem_nodeThreads (hwf : Wf js R C l) {j : ThreadId} : j ∈ nodeThreads C ↔ j ∈ js :=
  CrashRegistry.mem_nodeThreads.trans
    ⟨fun ⟨K, hK⟩ => hwf.mem_of_thread j K hK, fun hj => hwf.thread_of_mem j hj⟩

/-! ### Preservation by the operations -/

/-- A promise `k` with tag `t` made below the node `p`. -/
theorem Wf.insert_promise (hwf : Wf js R C l) {p : Parent} {K : OblIds} {k : OblId} {t : Tag}
    (hp : get? C p = some K) (hk : get? C (.obl k) = none) :
    Wf js (insert R k (t, p)) (insert (insert C p (K.insert k)) (.obl k) ∅) (l ++ [(k, t)]) := by
  have hpk : p ≠ .obl k := fun h => by rw [h, hk] at hp; cases hp
  have hRk : get? R k = none := by
    cases h : get? R k with
    | none => rfl
    | some x => obtain ⟨K', hK'⟩ := (hwf.obl_iff k).2 ⟨x, h⟩; rw [hK'] at hk; cases hk
  have hne : ∀ k' x, get? R k' = some x → k ≠ k' := fun k' x hx h => by
    subst h; rw [hRk] at hx; cases hx
  have hC : ∀ p', get? (insert (insert C p (K.insert k)) (.obl k) ∅) p' =
      if p' = .obl k then some ∅ else if p' = p then some (K.insert k) else get? C p' := by
    intro p'
    by_cases h1 : p' = .obl k
    · subst h1; rw [get?_insert_eq rfl, ite_eq_left rfl]
    · rw [get?_insert_ne (Ne.symm h1), ite_eq_right h1]
      by_cases h2 : p' = p
      · subst h2; rw [get?_insert_eq rfl, ite_eq_left rfl]
      · rw [get?_insert_ne (Ne.symm h2), ite_eq_right h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p' K' k' hK' hk'
    rw [hC] at hK'
    split at hK'
    · cases hK'; exact absurd hk' Std.ExtTreeSet.not_mem_empty
    · split at hK'
      · rename_i h2; subst h2; cases hK'
        rcases OblIds.mem_insert.1 hk' with rfl | hk'
        · exact ⟨t, get?_insert_eq rfl⟩
        · obtain ⟨t', ht'⟩ := hwf.parent_of_mem _ K k' hp hk'
          exact ⟨t', by rw [get?_insert_ne (hne k' _ ht')]; exact ht'⟩
      · obtain ⟨t', ht'⟩ := hwf.parent_of_mem _ K' k' hK' hk'
        exact ⟨t', by rw [get?_insert_ne (hne k' _ ht')]; exact ht'⟩
  · intro k' t' p' h
    by_cases hkk : k = k'
    · subst hkk
      rw [get?_insert_eq rfl] at h; cases h
      exact ⟨K.insert k, by rw [hC, ite_eq_right hpk, ite_eq_left rfl],
        OblIds.mem_insert.2 (.inl rfl)⟩
    · rw [get?_insert_ne hkk] at h
      obtain ⟨K', hK', hk'⟩ := hwf.mem_of_parent k' t' p' h
      have h1 : p' ≠ .obl k := fun e => by rw [e, hk] at hK'; cases hK'
      by_cases h2 : p' = p
      · subst h2
        have hKK : K' = K := Option.some.inj (hK'.symm.trans hp)
        subst hKK
        exact ⟨K'.insert k, by rw [hC, ite_eq_right h1, ite_eq_left rfl],
          OblIds.mem_insert.2 (.inr hk')⟩
      · exact ⟨K', by rw [hC, ite_eq_right h1, ite_eq_right h2]; exact hK', hk'⟩
  · intro k'
    rw [hC]
    by_cases hkk : k = k'
    · subst hkk; simp only [ite_true]
      exact ⟨fun _ => ⟨_, get?_insert_eq rfl⟩, fun _ => ⟨_, rfl⟩⟩
    · have h1 : (Parent.obl k' = .obl k) = False :=
        propext ⟨fun e => hkk (Parent.obl.inj e).symm, False.elim⟩
      rw [get?_insert_ne hkk]
      simp only [h1, ite_false]
      by_cases h2 : Parent.obl k' = p
      · rw [ite_eq_left h2]; subst h2
        exact ⟨fun _ => (hwf.obl_iff k').1 ⟨K, hp⟩, fun _ => ⟨_, rfl⟩⟩
      · rw [ite_eq_right h2]; exact hwf.obl_iff k'
  · intro j K' h
    rw [hC] at h
    split at h
    · rename_i h1; cases h1
    · split at h
      · rename_i h2; subst h2; exact hwf.mem_of_thread j K hp
      · exact hwf.mem_of_thread j K' h
  · intro j hj
    obtain ⟨K', hK'⟩ := hwf.thread_of_mem j hj
    have h1 : Parent.thread j ≠ .obl k := fun e => by cases e
    rw [hC, ite_eq_right h1]
    by_cases h2 : Parent.thread j = p
    · rw [ite_eq_left h2]; exact ⟨_, rfl⟩
    · rw [ite_eq_right h2]; exact ⟨K', hK'⟩
  · intro k' t' p' h
    by_cases hkk : k = k'
    · subst hkk; rw [get?_insert_eq rfl] at h; cases h
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [get?_insert_ne hkk] at h
      exact List.mem_append_left _ (hwf.mem_log k' t' p' h)

/-- The leaf promise `k` below `p` discharged. -/
theorem Wf.delete_promise (hwf : Wf js R C l) {p : Parent} {K : OblIds} {k : OblId} {t : Tag}
    (hk : get? R k = some (t, p)) (hkK : get? C (.obl k) = some ∅) (hp : get? C p = some K) :
    Wf js (delete R k) (insert (delete C (.obl k)) p (K.erase k)) l := by
  have hpk : p ≠ .obl k := fun h => by
    obtain ⟨K', hK', hkK'⟩ := hwf.mem_of_parent k t p hk
    rw [h, hkK] at hK'; cases hK'; exact Std.ExtTreeSet.not_mem_empty hkK'
  have hC : ∀ p', get? (insert (delete C (.obl k)) p (K.erase k)) p' =
      if p' = p then some (K.erase k) else if p' = .obl k then none else get? C p' := by
    intro p'
    by_cases h1 : p' = p
    · subst h1; rw [get?_insert_eq rfl, ite_eq_left rfl]
    · rw [get?_insert_ne (Ne.symm h1), ite_eq_right h1]
      by_cases h2 : p' = .obl k
      · subst h2; rw [get?_delete_eq rfl, ite_eq_left rfl]
      · rw [get?_delete_ne (Ne.symm h2), ite_eq_right h2]
  have hleaf : ∀ k' t' p', get? R k' = some (t', p') → p' ≠ .obl k := fun k' t' p' h e => by
    obtain ⟨K', hK', hk'⟩ := hwf.mem_of_parent k' t' p' h
    rw [e, hkK] at hK'; cases hK'; exact Std.ExtTreeSet.not_mem_empty hk'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p' K' k' hK' hk'
    rw [hC] at hK'
    by_cases h1 : p' = p
    · rw [ite_eq_left h1] at hK'; cases hK'; subst h1
      obtain ⟨hne, hk'⟩ := OblIds.mem_erase.1 hk'
      obtain ⟨t', ht'⟩ := hwf.parent_of_mem _ K k' hp hk'
      exact ⟨t', by rw [get?_delete_ne (Ne.symm hne)]; exact ht'⟩
    · rw [ite_eq_right h1] at hK'
      by_cases h2 : p' = .obl k
      · rw [ite_eq_left h2] at hK'; cases hK'
      · rw [ite_eq_right h2] at hK'
        obtain ⟨t', ht'⟩ := hwf.parent_of_mem _ K' k' hK' hk'
        have hne : k ≠ k' := fun e => by subst e; rw [hk] at ht'; cases ht'; exact h1 rfl
        exact ⟨t', by rw [get?_delete_ne hne]; exact ht'⟩
  · intro k' t' p' h
    by_cases hkk : k = k'
    · subst hkk; rw [get?_delete_eq rfl] at h; cases h
    · rw [get?_delete_ne hkk] at h
      obtain ⟨K', hK', hk'⟩ := hwf.mem_of_parent k' t' p' h
      by_cases h1 : p' = p
      · subst h1
        have hKK : K' = K := Option.some.inj (hK'.symm.trans hp)
        subst hKK
        exact ⟨K'.erase k, by rw [hC, ite_eq_left rfl], OblIds.mem_erase.2 ⟨Ne.symm hkk, hk'⟩⟩
      · exact ⟨K', by rw [hC, ite_eq_right h1, ite_eq_right (hleaf k' t' p' h)]; exact hK', hk'⟩
  · intro k'
    rw [hC]
    by_cases hkk : k = k'
    · subst hkk
      rw [ite_eq_right (Ne.symm hpk), ite_eq_left rfl, get?_delete_eq rfl]
      simp
    · rw [get?_delete_ne hkk]
      have h2 : Parent.obl k' ≠ .obl k := fun e => hkk (Parent.obl.inj e).symm
      by_cases h1 : Parent.obl k' = p
      · rw [ite_eq_left h1]; subst h1
        exact ⟨fun _ => (hwf.obl_iff k').1 ⟨K, hp⟩, fun _ => ⟨_, rfl⟩⟩
      · rw [ite_eq_right h1, ite_eq_right h2]; exact hwf.obl_iff k'
  · intro j K' h
    rw [hC] at h
    by_cases h1 : Parent.thread j = p
    · subst h1; exact hwf.mem_of_thread j K hp
    · rw [ite_eq_right h1, ite_eq_right (by intro e; cases e)] at h
      exact hwf.mem_of_thread j K' h
  · intro j hj
    obtain ⟨K', hK'⟩ := hwf.thread_of_mem j hj
    rw [hC]
    by_cases h1 : Parent.thread j = p
    · rw [ite_eq_left h1]; exact ⟨_, rfl⟩
    · have h2 : Parent.thread j ≠ .obl k := fun e => by cases e
      rw [ite_eq_right h1, ite_eq_right h2]; exact ⟨K', hK'⟩
  · intro k' t' p' h
    by_cases hkk : k = k'
    · subst hkk; rw [get?_delete_eq rfl] at h; cases h
    · rw [get?_delete_ne hkk] at h
      exact hwf.mem_log k' t' p' h

/-- The promise `k` moved from `p₁` to `p₂`. -/
theorem Wf.move (hwf : Wf js R C l) {p₁ p₂ : Parent} {K₁ K₂ : OblIds} {k : OblId} {t : Tag}
    (hk : get? R k = some (t, p₁)) (h₁ : get? C p₁ = some K₁) (h₂ : get? C p₂ = some K₂)
    (hne : p₁ ≠ p₂) :
    Wf js (insert R k (t, p₂)) (insert (insert C p₁ (K₁.erase k)) p₂ (K₂.insert k)) l := by
  have hC : ∀ p', get? (insert (insert C p₁ (K₁.erase k)) p₂ (K₂.insert k)) p' =
      if p' = p₂ then some (K₂.insert k) else if p' = p₁ then some (K₁.erase k) else get? C p' := by
    intro p'
    by_cases h2 : p' = p₂
    · subst h2; rw [get?_insert_eq rfl, ite_eq_left rfl]
    · rw [get?_insert_ne (Ne.symm h2), ite_eq_right h2]
      by_cases h1 : p' = p₁
      · subst h1; rw [get?_insert_eq rfl, ite_eq_left rfl]
      · rw [get?_insert_ne (Ne.symm h1), ite_eq_right h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p' K' k' hK' hk'
    rw [hC] at hK'
    by_cases h2 : p' = p₂
    · rw [ite_eq_left h2] at hK'; cases hK'; subst h2
      rcases OblIds.mem_insert.1 hk' with rfl | hk'
      · exact ⟨t, get?_insert_eq rfl⟩
      · obtain ⟨t', ht'⟩ := hwf.parent_of_mem _ K₂ k' h₂ hk'
        have hkk : k ≠ k' := fun e => by subst e; rw [hk] at ht'; cases ht'; exact hne rfl
        exact ⟨t', by rw [get?_insert_ne hkk]; exact ht'⟩
    · rw [ite_eq_right h2] at hK'
      by_cases h1 : p' = p₁
      · rw [ite_eq_left h1] at hK'; cases hK'; subst h1
        obtain ⟨hkk, hk'⟩ := OblIds.mem_erase.1 hk'
        obtain ⟨t', ht'⟩ := hwf.parent_of_mem _ K₁ k' h₁ hk'
        exact ⟨t', by rw [get?_insert_ne (Ne.symm hkk)]; exact ht'⟩
      · rw [ite_eq_right h1] at hK'
        obtain ⟨t', ht'⟩ := hwf.parent_of_mem _ K' k' hK' hk'
        have hkk : k ≠ k' := fun e => by subst e; rw [hk] at ht'; cases ht'; exact h1 rfl
        exact ⟨t', by rw [get?_insert_ne hkk]; exact ht'⟩
  · intro k' t' p' h
    by_cases hkk : k = k'
    · subst hkk; rw [get?_insert_eq rfl] at h; cases h
      exact ⟨K₂.insert k, by rw [hC, ite_eq_left rfl], OblIds.mem_insert.2 (.inl rfl)⟩
    · rw [get?_insert_ne hkk] at h
      obtain ⟨K', hK', hk'⟩ := hwf.mem_of_parent k' t' p' h
      by_cases h2 : p' = p₂
      · subst h2
        have hKK : K' = K₂ := Option.some.inj (hK'.symm.trans h₂)
        subst hKK
        exact ⟨K'.insert k, by rw [hC, ite_eq_left rfl], OblIds.mem_insert.2 (.inr hk')⟩
      · by_cases h1 : p' = p₁
        · subst h1
          have hKK : K' = K₁ := Option.some.inj (hK'.symm.trans h₁)
          subst hKK
          exact ⟨K'.erase k, by rw [hC, ite_eq_right h2, ite_eq_left rfl],
            OblIds.mem_erase.2 ⟨Ne.symm hkk, hk'⟩⟩
        · exact ⟨K', by rw [hC, ite_eq_right h2, ite_eq_right h1]; exact hK', hk'⟩
  · intro k'
    rw [hC]
    have hR : (∃ x, get? (insert R k (t, p₂)) k' = some x) ↔ ∃ x, get? R k' = some x := by
      by_cases hkk : k = k'
      · subst hkk; rw [get?_insert_eq rfl]; exact ⟨fun _ => ⟨_, hk⟩, fun _ => ⟨_, rfl⟩⟩
      · rw [get?_insert_ne hkk]
    rw [hR]
    by_cases h2 : Parent.obl k' = p₂
    · rw [ite_eq_left h2]; subst h2
      exact ⟨fun _ => (hwf.obl_iff k').1 ⟨K₂, h₂⟩, fun _ => ⟨_, rfl⟩⟩
    · rw [ite_eq_right h2]
      by_cases h1 : Parent.obl k' = p₁
      · rw [ite_eq_left h1]; subst h1
        exact ⟨fun _ => (hwf.obl_iff k').1 ⟨K₁, h₁⟩, fun _ => ⟨_, rfl⟩⟩
      · rw [ite_eq_right h1]; exact hwf.obl_iff k'
  · intro j K' h
    rw [hC] at h
    by_cases h2 : Parent.thread j = p₂
    · subst h2; exact hwf.mem_of_thread j K₂ h₂
    · rw [ite_eq_right h2] at h
      by_cases h1 : Parent.thread j = p₁
      · subst h1; exact hwf.mem_of_thread j K₁ h₁
      · rw [ite_eq_right h1] at h
        exact hwf.mem_of_thread j K' h
  · intro j hj
    obtain ⟨K', hK'⟩ := hwf.thread_of_mem j hj
    rw [hC]
    by_cases h2 : Parent.thread j = p₂
    · rw [ite_eq_left h2]; exact ⟨_, rfl⟩
    · rw [ite_eq_right h2]
      by_cases h1 : Parent.thread j = p₁
      · rw [ite_eq_left h1]; exact ⟨_, rfl⟩
      · rw [ite_eq_right h1]; exact ⟨K', hK'⟩
  · intro k' t' p' h
    by_cases hkk : k = k'
    · subst hkk; rw [get?_insert_eq rfl] at h; cases h
      exact hwf.mem_log k t p₁ hk
    · rw [get?_insert_ne hkk] at h
      exact hwf.mem_log k' t' p' h

/-- A member `j` added, with a node without children. -/
theorem Wf.insert_thread (hwf : Wf js R C l) {j : ThreadId} (hj : get? C (.thread j) = none) :
    Wf (js ++ [j]) R (insert C (.thread j) ∅) l := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hwf.mem_log⟩
  · intro p' K' k' hK' hk'
    by_cases h : Parent.thread j = p'
    · subst h; rw [get?_insert_eq rfl] at hK'; cases hK'
      exact absurd hk' Std.ExtTreeSet.not_mem_empty
    · rw [get?_insert_ne h] at hK'
      exact hwf.parent_of_mem p' K' k' hK' hk'
  · intro k' t' p' h
    obtain ⟨K', hK', hk'⟩ := hwf.mem_of_parent k' t' p' h
    have hne : Parent.thread j ≠ p' := fun e => by subst e; rw [hj] at hK'; cases hK'
    exact ⟨K', by rw [get?_insert_ne hne]; exact hK', hk'⟩
  · intro k'
    rw [get?_insert_ne (by intro e; cases e)]
    exact hwf.obl_iff k'
  · intro j' K' h
    by_cases hjj : Parent.thread j = .thread j'
    · cases hjj; exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [get?_insert_ne hjj] at h
      exact List.mem_append_left _ (hwf.mem_of_thread j' K' h)
  · intro j' hj'
    by_cases hjj : Parent.thread j = .thread j'
    · rw [get?_insert_eq hjj]; exact ⟨_, rfl⟩
    · rw [get?_insert_ne hjj]
      rcases List.mem_append.1 hj' with h | h
      · exact hwf.thread_of_mem j' h
      · exact absurd (congrArg Parent.thread (List.mem_singleton.1 h).symm) hjj

/-- The member `j`, whose node has no children, ended. -/
theorem Wf.delete_thread (hwf : Wf js R C l) {j : ThreadId} (hj : get? C (.thread j) = some ∅) :
    Wf (js.filter (· ≠ j)) R (delete C (.thread j)) l := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hwf.mem_log⟩
  · intro p' K' k' hK' hk'
    by_cases h : Parent.thread j = p'
    · subst h; rw [get?_delete_eq rfl] at hK'; cases hK'
    · rw [get?_delete_ne h] at hK'
      exact hwf.parent_of_mem p' K' k' hK' hk'
  · intro k' t' p' h
    obtain ⟨K', hK', hk'⟩ := hwf.mem_of_parent k' t' p' h
    have hne : Parent.thread j ≠ p' := fun e => by
      subst e; rw [hj] at hK'; cases hK'; exact Std.ExtTreeSet.not_mem_empty hk'
    exact ⟨K', by rw [get?_delete_ne hne]; exact hK', hk'⟩
  · intro k'
    rw [get?_delete_ne (by intro e; cases e)]
    exact hwf.obl_iff k'
  · intro j' K' h
    by_cases hjj : Parent.thread j = .thread j'
    · rw [get?_delete_eq hjj] at h; cases h
    · rw [get?_delete_ne hjj] at h
      exact List.mem_filter.2 ⟨hwf.mem_of_thread j' K' h,
        decide_eq_true fun e => hjj (congrArg Parent.thread e.symm)⟩
  · intro j' hj'
    obtain ⟨hj', hne⟩ := List.mem_filter.1 hj'
    have hne : j' ≠ j := of_decide_eq_true hne
    obtain ⟨K', hK'⟩ := hwf.thread_of_mem j' hj'
    exact ⟨K', by rw [get?_delete_ne (fun e => hne (Parent.thread.inj e).symm)]; exact hK'⟩

end Bookkeeping

end CrashRegistry

end Lantana
