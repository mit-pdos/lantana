/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Std.GenSetsInstances
public import Iris.Std.HeapInstances
public import Lantana.Prelude.List

/-! # Finite maps and sets keyed by naturals; functions as partial maps

`NatMap` and `NatSet`, the carriers of the maps and sets of ids (`Lantana.Prelude.Ids`); the
pointwise relations on maps, `MapForall2`, `CondRel` and `RelPreservesCond`, with their lemmas;
a key not in a map, `NatMap.fresh`; and `FunMap`, functions into `Option` as partial maps. -/

@[expose] public section

namespace Lantana

open Iris.Std LawfulPartialMap

/-- Finite maps keyed by naturals. -/
abbrev NatMap (V : Type _) := Std.ExtTreeMap Nat V compare

/-- Finite sets of naturals. -/
abbrev NatSet := Std.ExtTreeSet Nat compare

/-! ## Pointwise relations on finite maps -/

section MapRel

universe u

variable {A B V : Type _}

/-- `MapForall2 P m₁ m₂`: `m₁` and `m₂` have the same domain and `P k` relates their values at
every key `k` (stdpp `map_Forall2`). -/
def MapForall2 (P : Nat → A → B → Prop) (m₁ : NatMap A) (m₂ : NatMap B) : Prop :=
  ∀ k, Option.Rel (P k) (get? m₁ k) (get? m₂ k)

theorem MapForall2.inv {P : Nat → A → B → Prop} {m₁ : NatMap A} {m₂ : NatMap B}
    (h : MapForall2 P m₁ m₂) (k : Nat) :
    (get? m₁ k = none ∧ get? m₂ k = none) ∨
      ∃ a b, get? m₁ k = some a ∧ get? m₂ k = some b ∧ P k a b :=
  Option.Rel.inv (h k)

theorem mapForall2_intro {P : Nat → A → B → Prop} {m₁ : NatMap A} {m₂ : NatMap B}
    (h : ∀ k, (get? m₁ k = none ∧ get? m₂ k = none) ∨
      ∃ a b, get? m₁ k = some a ∧ get? m₂ k = some b ∧ P k a b) : MapForall2 P m₁ m₂ := by
  intro k
  rcases h k with ⟨e₁, e₂⟩ | ⟨a, b, e₁, e₂, hab⟩
  · rw [e₁, e₂]; exact .none
  · rw [e₁, e₂]; exact .some hab

theorem MapForall2.isSome_iff {P : Nat → A → B → Prop} {m₁ : NatMap A} {m₂ : NatMap B}
    (h : MapForall2 P m₁ m₂) (k : Nat) : (get? m₁ k).isSome ↔ (get? m₂ k).isSome := by
  rcases h.inv k with ⟨e₁, e₂⟩ | ⟨a, b, e₁, e₂, _⟩ <;> simp [e₁, e₂]

theorem MapForall2.lookup_left {P : Nat → A → B → Prop} {m₁ : NatMap A} {m₂ : NatMap B}
    (h : MapForall2 P m₁ m₂) {k : Nat} {a : A} (ha : get? m₁ k = some a) :
    ∃ b, get? m₂ k = some b ∧ P k a b := by
  rcases h.inv k with ⟨e₁, _⟩ | ⟨a', b, e₁, e₂, hab⟩
  · rw [ha] at e₁; cases e₁
  · rw [ha] at e₁; cases e₁; exact ⟨b, e₂, hab⟩

theorem MapForall2.lookup_right {P : Nat → A → B → Prop} {m₁ : NatMap A} {m₂ : NatMap B}
    (h : MapForall2 P m₁ m₂) {k : Nat} {b : B} (hb : get? m₂ k = some b) :
    ∃ a, get? m₁ k = some a ∧ P k a b := by
  rcases h.inv k with ⟨_, e₂⟩ | ⟨a, b', e₁, e₂, hab⟩
  · rw [hb] at e₂; cases e₂
  · rw [hb] at e₂; cases e₂; exact ⟨a, e₁, hab⟩

theorem MapForall2.lookup {P : Nat → A → B → Prop} {m₁ : NatMap A} {m₂ : NatMap B}
    (h : MapForall2 P m₁ m₂) {k : Nat} {a : A} {b : B} (ha : get? m₁ k = some a)
    (hb : get? m₂ k = some b) : P k a b := by
  obtain ⟨b', e₂, hab⟩ := h.lookup_left ha
  rw [hb] at e₂; cases e₂; exact hab

theorem MapForall2.none_left {P : Nat → A → B → Prop} {m₁ : NatMap A} {m₂ : NatMap B}
    (h : MapForall2 P m₁ m₂) {k : Nat} (hk : get? m₁ k = none) : get? m₂ k = none := by
  rcases h.inv k with ⟨_, e₂⟩ | ⟨a, b, e₁, _, _⟩
  · exact e₂
  · rw [hk] at e₁; cases e₁

theorem MapForall2.none_right {P : Nat → A → B → Prop} {m₁ : NatMap A} {m₂ : NatMap B}
    (h : MapForall2 P m₁ m₂) {k : Nat} (hk : get? m₂ k = none) : get? m₁ k = none := by
  rcases h.inv k with ⟨e₁, _⟩ | ⟨a, b, _, e₂, _⟩
  · exact e₁
  · rw [hk] at e₂; cases e₂

theorem MapForall2.imp {P Q : Nat → A → B → Prop} {m₁ : NatMap A} {m₂ : NatMap B}
    (h : MapForall2 P m₁ m₂) (hPQ : ∀ k a b, P k a b → Q k a b) : MapForall2 Q m₁ m₂ :=
  mapForall2_intro fun k => (h.inv k).imp id fun ⟨a, b, e₁, e₂, hab⟩ =>
    ⟨a, b, e₁, e₂, hPQ k a b hab⟩

theorem mapForall2_refl {P : Nat → V → V → Prop} (hP : ∀ k a, P k a a) (m : NatMap V) :
    MapForall2 P m m := by
  refine mapForall2_intro fun k => ?_
  cases e : get? m k with
  | none => exact .inl ⟨rfl, rfl⟩
  | some a => exact .inr ⟨a, a, rfl, rfl, hP k a⟩

theorem MapForall2.symm {P : Nat → V → V → Prop} (hP : ∀ k a b, P k a b → P k b a)
    {m₁ m₂ : NatMap V} (h : MapForall2 P m₁ m₂) : MapForall2 P m₂ m₁ :=
  mapForall2_intro fun k => (h.inv k).imp (fun ⟨e₁, e₂⟩ => ⟨e₂, e₁⟩)
    fun ⟨a, b, e₁, e₂, hab⟩ => ⟨b, a, e₂, e₁, hP k a b hab⟩

theorem MapForall2.trans {P : Nat → V → V → Prop} (hP : ∀ k a b c, P k a b → P k b c → P k a c)
    {m₁ m₂ m₃ : NatMap V} (h₁₂ : MapForall2 P m₁ m₂) (h₂₃ : MapForall2 P m₂ m₃) :
    MapForall2 P m₁ m₃ := by
  refine mapForall2_intro fun k => ?_
  rcases h₁₂.inv k with ⟨e₁, e₂⟩ | ⟨a, b, e₁, e₂, hab⟩
  · exact .inl ⟨e₁, h₂₃.none_left e₂⟩
  · obtain ⟨c, e₃, hbc⟩ := h₂₃.lookup_left e₂
    exact .inr ⟨a, c, e₁, e₃, hP k a b c hab hbc⟩

theorem mapForall2_empty {P : Nat → A → B → Prop} :
    MapForall2 P (∅ : NatMap A) (∅ : NatMap B) :=
  mapForall2_intro fun _ => .inl ⟨get?_empty _, get?_empty _⟩

/-- A relation that holds for every value of `m₁` can be realised by a map
(Rocq `map_Forall2_choice`, classical). -/
@[lantana_alias map_Forall2_choice]
theorem mapForall2_choice {A B : Type u} {P : Nat → A → B → Prop} (m₁ : NatMap A)
    (hP : ∀ k a, get? m₁ k = some a → ∃ b, P k a b) : ∃ m₂ : NatMap B, MapForall2 P m₁ m₂ := by
  classical
  let f : Nat → A → Option B := fun k a =>
    if h : ∃ b, P k a b then some (Classical.choose h) else none
  refine ⟨bindAlter f m₁, mapForall2_intro fun k => ?_⟩
  rw [get?_bindAlter]
  cases e : get? m₁ k with
  | none => exact .inl ⟨rfl, rfl⟩
  | some a =>
    have h := hP k a e
    refine .inr ⟨a, Classical.choose h, rfl, ?_, Classical.choose_spec h⟩
    simp [f, h]

/-! ### Conditional relations -/

/-- `CondRel C R m₁ m₂`: the values satisfying `C` take an `R` step, the others stay (Rocq
`obls_cond_rel`, `wits_cond_rel`). -/
def CondRel (C : Nat → V → Prop) (R : V → V → Prop) : NatMap V → NatMap V → Prop :=
  MapForall2 fun k v₁ v₂ => (C k v₁ ∧ R v₁ v₂) ∨ (¬C k v₁ ∧ v₁ = v₂)

/-- `R` preserves the condition `C` (Rocq `gl_rel_preserves_cond`, `wit_rel_preserves_cond`). -/
@[lantana_alias gl_rel_preserves_cond, lantana_alias wit_rel_preserves_cond]
def RelPreservesCond (C : Nat → V → Prop) (R : V → V → Prop) : Prop :=
  ∀ k v₁ v₂, C k v₁ → R v₁ v₂ → C k v₂

@[lantana_alias obls_cond_rel_dom, lantana_alias wits_cond_rel_dom]
theorem condRel_dom {C : Nat → V → Prop} {R : V → V → Prop} {m₁ m₂ : NatMap V}
    (h : CondRel C R m₁ m₂) (k : Nat) : (get? m₁ k).isSome ↔ (get? m₂ k).isSome :=
  MapForall2.isSome_iff h k

@[lantana_alias obls_cond_rel_tc_dom, lantana_alias wits_cond_rel_tc_dom]
theorem condRel_transGen_dom {C : Nat → V → Prop} {R : V → V → Prop} {m₁ m₂ : NatMap V}
    (h : Relation.TransGen (CondRel C R) m₁ m₂) (k : Nat) :
    (get? m₁ k).isSome ↔ (get? m₂ k).isSome := by
  induction h with
  | single h => exact condRel_dom h k
  | tail _ h ih => exact ih.trans (condRel_dom h k)

#lantana_ignore obls_cond_rel_rtc_dom
  "the reflexive case is trivial; see `condRel_transGen_dom`"
#lantana_ignore wits_cond_rel_rtc_dom
  "the reflexive case is trivial; see `condRel_transGen_dom`"

/-- If `C₁` and `C₂` are disjoint and `R` preserves `C₁`, the two steps compose to a step for
`C = C₁ ∨ C₂`. -/
@[lantana_alias obls_cond_rel_split_cond, lantana_alias wits_cond_rel_split_cond]
theorem condRel_split_cond {C C₁ C₂ : Nat → V → Prop} {R : V → V → Prop}
    {m₁ m₂ m₃ : NatMap V} (hC : ∀ k v, C k v ↔ C₁ k v ∨ C₂ k v)
    (hdisj : ∀ k v, ¬C₁ k v ∨ ¬C₂ k v) (hpres : RelPreservesCond C₁ R)
    (h₁₂ : CondRel C₁ R m₁ m₂) (h₂₃ : CondRel C₂ R m₂ m₃) : CondRel C R m₁ m₃ := by
  refine mapForall2_intro fun k => ?_
  rcases MapForall2.inv h₁₂ k with ⟨e₁, e₂⟩ | ⟨a, b, e₁, e₂, hab⟩
  · exact .inl ⟨e₁, MapForall2.none_left h₂₃ e₂⟩
  obtain ⟨c, e₃, hbc⟩ := MapForall2.lookup_left h₂₃ e₂
  refine .inr ⟨a, c, e₁, e₃, ?_⟩
  rcases hab with ⟨hC₁, hR₁⟩ | ⟨hC₁, rfl⟩ <;> rcases hbc with ⟨hC₂, hR₂⟩ | ⟨hC₂, rfl⟩
  · exact ((hdisj k b).resolve_left (fun h => h (hpres _ _ _ hC₁ hR₁)) hC₂).elim
  · exact .inl ⟨(hC k a).2 (.inl hC₁), hR₁⟩
  · exact .inl ⟨(hC k a).2 (.inr hC₂), hR₂⟩
  · exact .inr ⟨fun h => ((hC k a).1 h).elim hC₁ hC₂, rfl⟩

@[lantana_alias obls_cond_rel_iff_lookup, lantana_alias wits_cond_rel_iff_lookup]
theorem condRel_iff_lookup {C₁ C₂ : Nat → V → Prop} {R : V → V → Prop} {m₁ m₂ : NatMap V}
    (h : CondRel C₁ R m₁ m₂) (hC : ∀ k v, get? m₁ k = some v → (C₁ k v ↔ C₂ k v)) :
    CondRel C₂ R m₁ m₂ := by
  refine mapForall2_intro fun k => ?_
  rcases MapForall2.inv h k with ⟨e₁, e₂⟩ | ⟨a, b, e₁, e₂, hab⟩
  · exact .inl ⟨e₁, e₂⟩
  refine .inr ⟨a, b, e₁, e₂, ?_⟩
  have hCk := hC k a e₁
  rcases hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl ⟨hCk.1 h₁, h₂⟩
  · exact .inr ⟨fun h => h₁ (hCk.2 h), h₂⟩

@[lantana_alias obls_cond_rel_iff, lantana_alias wits_cond_rel_iff]
theorem condRel_iff {C₁ C₂ : Nat → V → Prop} {R : V → V → Prop} {m₁ m₂ : NatMap V}
    (h : CondRel C₁ R m₁ m₂) (hC : ∀ k v, C₁ k v ↔ C₂ k v) : CondRel C₂ R m₁ m₂ :=
  condRel_iff_lookup h fun k v _ => hC k v

end MapRel

/-! ## Fresh keys -/

private theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- A key above every key of `m`, hence not in `m`. -/
def NatMap.fresh {V : Type _} (m : NatMap V) : Nat :=
  ((toList m).map Prod.fst).foldr max 0 + 1

theorem NatMap.get?_fresh {V : Type _} (m : NatMap V) : get? m (NatMap.fresh m) = none := by
  cases e : get? m (NatMap.fresh m) with
  | none => rfl
  | some v =>
    have hmem : NatMap.fresh m ∈ (toList m).map Prod.fst :=
      List.mem_map.mpr ⟨(NatMap.fresh m, v), toList_get.mpr e, rfl⟩
    have := le_foldr_max hmem
    simp only [NatMap.fresh] at this
    omega

/-! ## Partial maps as functions -/

/-- Functions `K → Option V` as partial maps (Iris-Lean's `PartialMap` instance), under a name
on which `insert` and `delete` elaborate. -/
abbrev FunMap (K V : Type _) := K → Option V

namespace FunMap

variable {K V : Type _}

theorem empty_apply (k : K) : (∅ : FunMap K V) k = none := rfl

theorem insert_apply [DecidableEq K] (m : FunMap K V) (k : K) (v : V) (k' : K) :
    (insert m k v : FunMap K V) k' = if k = k' then some v else m k' := rfl

theorem delete_apply [DecidableEq K] (m : FunMap K V) (k k' : K) :
    (delete m k : FunMap K V) k' = if k = k' then none else m k' := rfl

end FunMap

end Lantana
