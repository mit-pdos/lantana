/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init

/-! # Facts on `List` and `Option`

General lemmas in the namespaces of their types: the entries of a list at an index, a partial map
that keeps a list without duplicates, the maximum of a list of naturals as a fold, and the
inversion of `Option.Rel`.
-/

@[expose] public section

theorem List.lt_length_of_getElem? {α : Type _} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : i < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem List.IsPrefix.getElem?_eq_some {α : Type _} {l₁ l₂ : List α} {i : Nat} {a : α}
    (h : l₁ <+: l₂) (hi : l₁[i]? = some a) : l₂[i]? = some a := by
  obtain ⟨t, rfl⟩ := h
  grind

theorem List.getLast?_eq_getElem?_of_length {α : Type _} {l : List α} {i : Nat} {a : α}
    (hlen : l.length = i + 1) (hlast : l.getLast? = some a) : l[i]? = some a := by
  rw [List.getLast?_eq_getElem?, hlen] at hlast
  simpa using hlast

theorem List.getLast?_take_succ_of_getElem? {α : Type _} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : (l.take (i + 1)).getLast? = some a := by
  have hlt := List.lt_length_of_getElem? h
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega),
    Nat.add_sub_cancel, List.getElem?_take_of_lt (Nat.lt_succ_self i)]
  exact h

theorem List.getElem?_set_append {α : Type _} {l l' : List α} {i : Nat} {a b : α}
    (h : l[i]? = some a) : (l.set i b ++ l')[i]? = some b := by
  have hlt : i < l.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left (by simpa using hlt)]
  simp [hlt]

theorem List.set_eq_of_getElem? {α : Type _} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : l.set i a = l := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h
  rw [← heq, List.set_getElem_self hlt]

/-- The entry at an index from `1` on of a prefix of `[0, 1]` is `1`. -/
theorem List.eq_one_of_prefix {l : List Nat} {t v : Nat} (hpre : l <+: [0, 1])
    (hv : l[t]? = some v) (ht : 1 ≤ t) : v = 1 := by
  have h : ([0, 1] : List Nat)[t]? = some v := by
    obtain ⟨s, hs⟩ := hpre
    rw [← hs, List.getElem?_append_left (List.lt_length_of_getElem? hv)]
    exact hv
  rcases t with _ | _ | t
  · exact absurd ht (Nat.lt_irrefl 0)
  · exact (Option.some.inj h).symm
  · simp at h

theorem List.Nodup.filterMap {α β : Type _} {f : α → Option β}
    (h : ∀ a a' b, f a = some b → f a' = some b → a = a') :
    ∀ {l : List α}, l.Nodup → (l.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hl => by
    rw [List.nodup_cons] at hl
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none => exact List.Nodup.filterMap h hl.2
    | some b =>
      refine List.nodup_cons.2 ⟨fun hb => ?_, List.Nodup.filterMap h hl.2⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.1 hb
      exact hl.1 (h a a' b hfa hfa' ▸ ha')

theorem List.le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- The statement writes `Option.none`: in this namespace `none` is a constructor of
`Option.Rel`. -/
theorem Option.Rel.inv {α β : Type _} {r : α → β → Prop} {o₁ : Option α} {o₂ : Option β}
    (h : Option.Rel r o₁ o₂) :
    (o₁ = Option.none ∧ o₂ = Option.none) ∨
      ∃ a b, o₁ = Option.some a ∧ o₂ = Option.some b ∧ r a b := by
  cases h with
  | none => exact .inl ⟨rfl, rfl⟩
  | some hab => exact .inr ⟨_, _, rfl, rfl, hab⟩
