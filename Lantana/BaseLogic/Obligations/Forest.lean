/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Obligations.ModelRel

/-! # The obligation forest: pure part

Every live obligation is a node of the forest, with a parent: a thread of the pool or another
live obligation. A node below an obligation `c` has the owner of `c` and strictly more fuel, so
fuel decreases strictly towards the roots and the forest is acyclic for free. The parent map
`Par : OblMap Parent` is the only data: the children of a parent and the subtree of a node are
defined from it. A pool is a count `tc` of threads `0, …, tc - 1`. See `docs/model.md`, §1.
-/

@[expose] public section

namespace Lantana.Model

open Iris.Std LawfulPartialMap
open Ordinals

/-! ## Reading the model -/

namespace Obligations

/-- `x` is a live (assigned) obligation. -/
def Live (Ω : Obligations) (x : OblId) : Prop :=
  ∃ a t, get? Ω x = some (.assigned a t)

/-- The fuel of `x` (`0` if `x` is not assigned). -/
def fuelOf (Ω : Obligations) (x : OblId) : Fuel :=
  match get? Ω x with
  | some (.assigned a _) => a
  | _ => 0

/-- The owner of `x`, if it is assigned. -/
def ownerOf (Ω : Obligations) (x : OblId) : Option ThreadId :=
  match get? Ω x with
  | some (.assigned _ t) => some t
  | _ => none

theorem fuelOf_eq {Ω : Obligations} {x : OblId} {a : Fuel} {t : ThreadId}
    (h : get? Ω x = some (.assigned a t)) : Ω.fuelOf x = a := by
  simp [fuelOf, h]

theorem ownerOf_eq {Ω : Obligations} {x : OblId} {a : Fuel} {t : ThreadId}
    (h : get? Ω x = some (.assigned a t)) : Ω.ownerOf x = some t := by
  simp [ownerOf, h]

theorem ownerOf_eq_some {Ω : Obligations} {x : OblId} {t : ThreadId} :
    Ω.ownerOf x = some t ↔ ∃ a, get? Ω x = some (.assigned a t) := by
  unfold ownerOf
  cases get? Ω x with
  | none => simp
  | some g => cases g <;> simp

theorem live_iff_ownerOf {Ω : Obligations} {x : OblId} : Ω.Live x ↔ (Ω.ownerOf x).isSome := by
  unfold Live ownerOf
  cases get? Ω x with
  | none => simp
  | some g => cases g <;> simp

theorem live_of_ownerOf {Ω : Obligations} {x : OblId} {t : ThreadId} (h : Ω.ownerOf x = some t) :
    Ω.Live x :=
  live_iff_ownerOf.2 (by simp [h])

theorem ownerOf_of_live {Ω : Obligations} {x : OblId} (h : Ω.Live x) :
    ∃ t, Ω.ownerOf x = some t := by
  have h' := live_iff_ownerOf.1 h
  cases e : Ω.ownerOf x with
  | none => simp [e] at h'
  | some t => exact ⟨t, rfl⟩

theorem not_live_of_none {Ω : Obligations} {x : OblId} (h : get? Ω x = none) : ¬Ω.Live x := by
  rintro ⟨a, t, h'⟩
  simp [h] at h'

theorem fuelOf_insert_ne {Ω : Obligations} {k x : OblId} {g : Obligation} (h : k ≠ x) :
    fuelOf (insert Ω k g) x = Ω.fuelOf x := by
  simp only [fuelOf, get?_insert_ne h]

theorem ownerOf_insert_ne {Ω : Obligations} {k x : OblId} {g : Obligation} (h : k ≠ x) :
    ownerOf (insert Ω k g) x = Ω.ownerOf x := by
  simp only [ownerOf, get?_insert_ne h]

theorem live_insert_ne {Ω : Obligations} {k x : OblId} {g : Obligation} (h : k ≠ x) :
    Live (insert Ω k g) x ↔ Ω.Live x := by
  simp only [Live, get?_insert_ne h]

theorem fuelOf_insert_assigned {Ω : Obligations} {k : OblId} {a : Fuel} {i : ThreadId} :
    fuelOf (insert Ω k (.assigned a i)) k = a :=
  fuelOf_eq (get?_insert_eq rfl)

theorem ownerOf_insert_assigned {Ω : Obligations} {k : OblId} {a : Fuel} {i : ThreadId} :
    ownerOf (insert Ω k (.assigned a i)) k = some i :=
  ownerOf_eq (get?_insert_eq rfl)

theorem live_insert_assigned {Ω : Obligations} {k : OblId} {a : Fuel} {i : ThreadId} :
    Live (insert Ω k (.assigned a i)) k :=
  ⟨a, i, get?_insert_eq rfl⟩

theorem fuelOf_insert_discharged {Ω : Obligations} {k : OblId} :
    fuelOf (insert Ω k .discharged) k = 0 := by
  simp only [fuelOf, get?_insert_eq]

theorem ownerOf_insert_discharged {Ω : Obligations} {k : OblId} :
    ownerOf (insert Ω k .discharged) k = none := by
  simp only [ownerOf, get?_insert_eq]

theorem not_live_insert_discharged {Ω : Obligations} {k : OblId} :
    ¬Live (insert Ω k .discharged) k := by
  rintro ⟨a, t, h⟩
  simp [get?_insert_eq] at h

/-- The parent `p` belongs to the thread `j`: it is `j`, or an obligation owned by `j`. -/
def OwnedBy (Ω : Obligations) (p : Parent) (j : ThreadId) : Prop :=
  match p with
  | .thread j' => j' = j
  | .obl q => Ω.ownerOf q = some j

/-- The parent `p` belongs to the thread `j`, with fuel below `π` if it is an obligation: `p` can
be the parent of a node of owner `j` and fuel `π` (`ForestWf`). -/
def OwnedBelow (Ω : Obligations) (p : Parent) (j : ThreadId) (π : Fuel) : Prop :=
  match p with
  | .thread j' => j' = j
  | .obl q => Ω.ownerOf q = some j ∧ Ω.fuelOf q < π

theorem OwnedBelow.ownedBy {Ω : Obligations} {p : Parent} {j : ThreadId} {π : Fuel}
    (h : Ω.OwnedBelow p j π) : Ω.OwnedBy p j := by
  cases p with
  | thread _ => exact h
  | obl _ => exact h.1

theorem OwnedBelow.mono {Ω : Obligations} {p : Parent} {j : ThreadId} {π π' : Fuel}
    (h : Ω.OwnedBelow p j π) (hπ : π ≤ π') : Ω.OwnedBelow p j π' := by
  cases p with
  | thread _ => exact h
  | obl _ => exact ⟨h.1, Ordinal.lt_of_lt_of_le h.2 hπ⟩

/-! ## Physical steps of a thread -/

namespace CondProgress

variable {Ω Ω' : Obligations} {i : ThreadId} (hp : CondProgress (Obligation.CondOwner i) Ω Ω')
include hp

theorem owned {x : OblId} {a : Fuel} (hx : get? Ω x = some (.assigned a i)) :
    ∃ a' t', get? Ω' x = some (.assigned a' t') ∧ a' < a := by
  obtain ⟨g', e', hr⟩ := MapForall2.lookup_left hp.1 hx
  have hkeep : Obligation.Keep (.assigned a i) g' := MapForall2.lookup hp.2 hx e'
  rcases hr with ⟨_, hs | hs⟩ | ⟨hn, _⟩
  · cases g' with
    | assigned a' t' => exact ⟨a', t', e', hs⟩
    | discharged => simp at hs
  · cases g' <;> simp_all [Obligation.Keep]
  · exact absurd rfl hn

theorem other {x : OblId} {g : Obligation} (hx : get? Ω x = some g)
    (hn : ¬Obligation.CondOwner i x g) : get? Ω' x = some g := by
  obtain ⟨g', e', hr⟩ := MapForall2.lookup_left hp.1 hx
  rcases hr with ⟨hc, _⟩ | ⟨_, rfl⟩
  · exact absurd hc hn
  · exact e'

theorem live_iff (x : OblId) : Ω.Live x ↔ Ω'.Live x := by
  constructor
  · rintro ⟨a, t, hx⟩
    by_cases ht : t = i
    · subst ht
      obtain ⟨a', t', hx', _⟩ := hp.owned hx
      exact ⟨a', t', hx'⟩
    · exact ⟨a, t, hp.other hx ht⟩
  · rintro ⟨a', t', hx'⟩
    obtain ⟨g, e, hkeep⟩ := MapForall2.lookup_right hp.2 hx'
    cases g with
    | assigned a t => exact ⟨a, t, e⟩
    | discharged => simp [Obligation.Keep] at hkeep

theorem fuelOf_lt {x : OblId} (hx : Ω.ownerOf x = some i) : Ω'.fuelOf x < Ω.fuelOf x := by
  obtain ⟨a, ha⟩ := Obligations.ownerOf_eq_some.1 hx
  obtain ⟨a', t', ha', hlt⟩ := hp.owned ha
  rw [Obligations.fuelOf_eq ha, Obligations.fuelOf_eq ha']
  exact hlt

theorem get?_of_ne {x : OblId} (hx : Ω.ownerOf x ≠ some i) : get? Ω' x = get? Ω x := by
  cases e : get? Ω x with
  | none => exact MapForall2.none_left hp.1 e
  | some g =>
    refine hp.other e ?_
    cases g with
    | assigned a t => exact fun h => hx (Obligations.ownerOf_eq (h ▸ e))
    | discharged => exact id

theorem fuelOf_of_ne {x : OblId} (hx : Ω.ownerOf x ≠ some i) : Ω'.fuelOf x = Ω.fuelOf x := by
  simp only [Obligations.fuelOf, hp.get?_of_ne hx]

theorem ownerOf_of_ne {x : OblId} (hx : Ω.ownerOf x ≠ some i) :
    Ω'.ownerOf x = Ω.ownerOf x := by
  simp only [Obligations.ownerOf, hp.get?_of_ne hx]

theorem fuelOf_le (x : OblId) : Ω'.fuelOf x ≤ Ω.fuelOf x := by
  by_cases ho : Ω.ownerOf x = some i
  · exact Ordinal.le_of_lt (hp.fuelOf_lt ho)
  · exact Ordinal.le_of_eq (hp.fuelOf_of_ne ho)

end CondProgress

end Obligations

/-! ## Children, owned nodes and subtrees -/

namespace Forest

/-- The children of `p`: the nodes whose parent is `p`. -/
def kids (Par : OblMap Parent) (p : Parent) : OblIds :=
  FiniteMap.dom_set (PartialMap.filter (fun _ q => decide (q = p)) Par)

/-- The nodes owned by thread `i`. -/
def owned (Ω : Obligations) (Par : OblMap Parent) (i : ThreadId) : OblIds :=
  FiniteMap.dom_set (PartialMap.filter (fun x _ => decide (Ω.ownerOf x = some i)) Par)

/-- `x` is a child of the obligation `c`. -/
def ChildOf (Par : OblMap Parent) (x c : OblId) : Prop :=
  get? Par x = some (.obl c)

open Classical in
/-- `k` and all its descendants. -/
noncomputable def subtree (Par : OblMap Parent) (k : OblId) : OblIds :=
  {k} ∪ FiniteMap.dom_set
    (PartialMap.filter (fun x _ => decide (Relation.TransGen (ChildOf Par) x k)) Par)

@[simp] theorem mem_kids {Par : OblMap Parent} {p : Parent} {x : OblId} :
    x ∈ kids Par p ↔ get? Par x = some p := by
  rw [kids, LawfulFiniteMap.mem_dom_set, get?_filter]
  cases get? Par x <;> simp

@[simp] theorem mem_owned {Ω : Obligations} {Par : OblMap Parent} {i : ThreadId} {x : OblId} :
    x ∈ owned Ω Par i ↔ (get? Par x).isSome ∧ Ω.ownerOf x = some i := by
  rw [owned, LawfulFiniteMap.mem_dom_set, get?_filter]
  cases get? Par x <;> simp

theorem transGen_childOf_isSome {Par : OblMap Parent} {x k : OblId}
    (h : Relation.TransGen (ChildOf Par) x k) : (get? Par x).isSome := by
  induction h with
  | single h => simp [ChildOf] at h; simp [h]
  | tail _ _ ih => exact ih

theorem mem_subtree {Par : OblMap Parent} {k x : OblId} :
    x ∈ subtree Par k ↔ x = k ∨ Relation.TransGen (ChildOf Par) x k := by
  classical
  rw [subtree, LawfulSet.mem_union, LawfulSet.mem_singleton, LawfulFiniteMap.mem_dom_set,
    get?_filter]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · cases e : get? Par x with
    | none => simp [e] at h
    | some p => simp_all
  · have hs := transGen_childOf_isSome h
    cases e : get? Par x with
    | none => simp [e] at hs
    | some p => simp [h]

/-! ### Children -/

theorem kids_empty (p : Parent) : kids (∅ : OblMap Parent) p = ∅ :=
  LawfulSet.ext fun x => by simp [get?_empty, LawfulSet.mem_empty]

theorem eq_empty_iff_forall_not_mem {s : OblIds} : s = ∅ ↔ ∀ x, x ∉ s :=
  ⟨fun h x hx => by rw [h] at hx; exact LawfulSet.mem_empty hx,
   fun h => LawfulSet.ext fun x => ⟨fun hx => (h x hx).elim,
     fun hx => (LawfulSet.mem_empty hx).elim⟩⟩

theorem kids_eq_empty {Par : OblMap Parent} {p : Parent} :
    kids Par p = ∅ ↔ ∀ x, get? Par x ≠ some p := by
  rw [eq_empty_iff_forall_not_mem]
  simp

theorem kids_insert_self {Par : OblMap Parent} {k : OblId} {p : Parent} :
    kids (insert Par k p) p = {k} ∪ kids Par p :=
  LawfulSet.ext fun x => by
    rw [LawfulSet.mem_union, LawfulSet.mem_singleton, mem_kids, mem_kids]
    by_cases h : k = x
    · subst h; simp [get?_insert_eq]
    · rw [get?_insert_ne h]; exact ⟨.inr, fun h' => h'.elim (fun e => (h e.symm).elim) id⟩

theorem kids_insert_ne {Par : OblMap Parent} {k : OblId} {p q : Parent} (hpq : p ≠ q) :
    kids (insert Par k p) q = kids Par q \ {k} :=
  LawfulSet.ext fun x => by
    rw [LawfulSet.mem_diff, LawfulSet.mem_singleton, mem_kids, mem_kids]
    by_cases h : k = x
    · subst h; simp [get?_insert_eq, hpq]
    · rw [get?_insert_ne h]; exact ⟨fun h' => ⟨h', fun e => h e.symm⟩, And.left⟩

theorem kids_delete {Par : OblMap Parent} {k : OblId} {q : Parent} :
    kids (delete Par k) q = kids Par q \ {k} :=
  LawfulSet.ext fun x => by
    rw [LawfulSet.mem_diff, LawfulSet.mem_singleton, mem_kids, mem_kids]
    by_cases h : k = x
    · subst h; simp [get?_delete_eq]
    · rw [get?_delete_ne h]; exact ⟨fun h' => ⟨h', fun e => h e.symm⟩, And.left⟩

/-! ### Owned nodes -/

theorem owned_ext {Ω Ω' : Obligations} {Par : OblMap Parent} {i : ThreadId}
    (h : ∀ x, (get? Par x).isSome → Ω'.ownerOf x = Ω.ownerOf x) :
    owned Ω' Par i = owned Ω Par i :=
  LawfulSet.ext fun x => by
    rw [mem_owned, mem_owned]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h x h₁ ▸ h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, (h x h₁).symm ▸ h₂⟩⟩

theorem owned_insert_of_isSome {Ω : Obligations} {Par : OblMap Parent} {k : OblId} {p : Parent}
    {i : ThreadId} (hk : (get? Par k).isSome) : owned Ω (insert Par k p) i = owned Ω Par i :=
  LawfulSet.ext fun x => by
    rw [mem_owned, mem_owned]
    by_cases h : k = x
    · subst h; simp [get?_insert_eq, hk]
    · rw [get?_insert_ne h]

theorem owned_insert_same {Ω : Obligations} {Par : OblMap Parent} {k : OblId} {p : Parent}
    {a : Fuel} {i : ThreadId} :
    owned (insert Ω k (.assigned a i)) (insert Par k p) i = {k} ∪ owned Ω Par i :=
  LawfulSet.ext fun x => by
    rw [mem_owned, LawfulSet.mem_union, LawfulSet.mem_singleton, mem_owned]
    by_cases h : k = x
    · subst h; simp [get?_insert_eq, Obligations.ownerOf_insert_assigned]
    · rw [get?_insert_ne h, Obligations.ownerOf_insert_ne h]
      exact ⟨.inr, fun h' => h'.elim (fun e => (h e.symm).elim) id⟩

theorem owned_insert_other {Ω : Obligations} {Par : OblMap Parent} {k : OblId} {p : Parent}
    {a : Fuel} {i j : ThreadId} (hk : get? Par k = none) (hj : j ≠ i) :
    owned (insert Ω k (.assigned a i)) (insert Par k p) j = owned Ω Par j :=
  LawfulSet.ext fun x => by
    rw [mem_owned, mem_owned]
    by_cases h : k = x
    · subst h; simp [Obligations.ownerOf_insert_assigned, hk, Ne.symm hj]
    · rw [get?_insert_ne h, Obligations.ownerOf_insert_ne h]

theorem owned_insert_delete {Ω : Obligations} {Par : OblMap Parent} {k : OblId} {g : Obligation}
    {j : ThreadId} :
    owned (insert Ω k g) (delete Par k) j = owned Ω Par j \ {k} :=
  LawfulSet.ext fun x => by
    rw [mem_owned, LawfulSet.mem_diff, LawfulSet.mem_singleton, mem_owned]
    by_cases h : k = x
    · subst h; simp [get?_delete_eq]
    · rw [get?_delete_ne h, Obligations.ownerOf_insert_ne h]
      exact ⟨fun h' => ⟨h', fun e => h e.symm⟩, And.left⟩

/-! ### Subtrees -/

theorem subtree_root (Par : OblMap Parent) (k : OblId) : k ∈ subtree Par k :=
  mem_subtree.2 (.inl rfl)

theorem subtree_closed {Par : OblMap Parent} {k x c : OblId} (hx : get? Par x = some (.obl c))
    (hc : c ∈ subtree Par k) : x ∈ subtree Par k := by
  rw [mem_subtree] at hc ⊢
  rcases hc with rfl | hc
  · exact .inr (.single hx)
  · exact .inr (.trans (.single hx) hc)

theorem transGen_inv_head {α : Sort _} {r : α → α → Prop} {x k : α}
    (h : Relation.TransGen r x k) : r x k ∨ ∃ c, r x c ∧ Relation.TransGen r c k := by
  induction h with
  | single h => exact .inl h
  | tail _ h₂ ih =>
    rcases ih with h₁ | ⟨c, h₁, h₁'⟩
    · exact .inr ⟨_, h₁, .single h₂⟩
    · exact .inr ⟨c, h₁, .tail h₁' h₂⟩

theorem subtree_inv {Par : OblMap Parent} {k x : OblId} (hx : x ∈ subtree Par k) :
    x = k ∨ ∃ c, get? Par x = some (.obl c) ∧ c ∈ subtree Par k := by
  rw [mem_subtree] at hx
  rcases hx with rfl | hx
  · exact .inl rfl
  · rcases transGen_inv_head hx with h | ⟨c, h, hc⟩
    · exact .inr ⟨_, h, subtree_root Par k⟩
    · exact .inr ⟨c, h, mem_subtree.2 (.inr hc)⟩

end Forest

/-! ## Well-formedness of the forest -/

/-- Well-formedness of the forest `Par` over the obligations `Ω` with `tc` threads. -/
structure ForestWf (Ω : Obligations) (tc : Nat) (Par : OblMap Parent) : Prop where
  /-- The nodes are the live obligations. -/
  par_live : ∀ x, (get? Par x).isSome ↔ Ω.Live x
  /-- A node below a thread is owned by it. -/
  thread : ∀ x i, get? Par x = some (.thread i) → Ω.ownerOf x = some i
  /-- A node below an obligation has its owner and strictly more fuel. -/
  obl : ∀ x c, get? Par x = some (.obl c) →
    Ω.ownerOf c = Ω.ownerOf x ∧ Ω.fuelOf c < Ω.fuelOf x
  /-- Owners are threads of the pool. -/
  owner : ∀ x i, Ω.ownerOf x = some i → i < tc

namespace ForestWf

variable {Ω Ω' : Obligations} {tc : Nat} {Par : OblMap Parent}

open Forest

theorem live_of_isSome (wf : ForestWf Ω tc Par) {x : OblId} (hx : (get? Par x).isSome) :
    Ω.Live x :=
  (wf.par_live x).1 hx

theorem isSome_of_live (wf : ForestWf Ω tc Par) {x : OblId} (hx : Ω.Live x) :
    (get? Par x).isSome :=
  (wf.par_live x).2 hx

theorem isSome_of_ownerOf (wf : ForestWf Ω tc Par) {x : OblId} {t : ThreadId}
    (hx : Ω.ownerOf x = some t) : (get? Par x).isSome :=
  wf.isSome_of_live (Obligations.live_of_ownerOf hx)

theorem none_of_none (wf : ForestWf Ω tc Par) {x : OblId} (hx : get? Ω x = none) :
    get? Par x = none := by
  cases e : get? Par x with
  | none => rfl
  | some p => exact absurd (wf.live_of_isSome (by simp [e])) (Obligations.not_live_of_none hx)

theorem thread_lt (wf : ForestWf Ω tc Par) {x : OblId} {i : ThreadId}
    (hx : get? Par x = some (.thread i)) : i < tc :=
  wf.owner x i (wf.thread x i hx)

theorem par_obl (wf : ForestWf Ω tc Par) {x c : OblId} (hx : get? Par x = some (.obl c)) :
    (get? Par c).isSome := by
  obtain ⟨t, ht⟩ := Obligations.ownerOf_of_live (wf.live_of_isSome (x := x) (by simp [hx]))
  exact wf.isSome_of_ownerOf ((wf.obl x c hx).1.trans ht)

theorem kids_live (wf : ForestWf Ω tc Par) {p : Parent} {x : OblId} (hx : x ∈ kids Par p) :
    Ω.Live x :=
  wf.live_of_isSome (by rw [mem_kids] at hx; simp [hx])

theorem kids_obl_of_none (wf : ForestWf Ω tc Par) {k : OblId} (hk : get? Par k = none) :
    kids Par (.obl k) = ∅ :=
  kids_eq_empty.2 fun x hx => by simpa [hk] using wf.par_obl hx

theorem empty (tc : Nat) : ForestWf ∅ tc ∅ where
  par_live x := by simp [get?_empty, Obligations.not_live_of_none (get?_empty x)]
  thread x i h := by simp [get?_empty] at h
  obl x c h := by simp [get?_empty] at h
  owner x i h := by simp [Obligations.ownerOf, get?_empty] at h

theorem mono_tc (wf : ForestWf Ω tc Par) {tc' : Nat} (h : tc ≤ tc') : ForestWf Ω tc' Par where
  par_live := wf.par_live
  thread := wf.thread
  obl := wf.obl
  owner x i hx := Nat.lt_of_lt_of_le (wf.owner x i hx) h

theorem alloc_thread (wf : ForestWf Ω tc Par) : ForestWf Ω (tc + 1) Par :=
  wf.mono_tc (Nat.le_succ tc)

theorem kids_thread_of_le (wf : ForestWf Ω tc Par) {i : ThreadId} (hi : tc ≤ i) :
    kids Par (.thread i) = ∅ :=
  kids_eq_empty.2 fun x hx =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (wf.owner x i (wf.thread x i hx)) hi)

theorem owned_of_le (wf : ForestWf Ω tc Par) {i : ThreadId} (hi : tc ≤ i) :
    owned Ω Par i = ∅ :=
  eq_empty_iff_forall_not_mem.2 fun x hx => by
    rw [mem_owned] at hx
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (wf.owner x i hx.2) hi)

theorem owned_empty (wf : ForestWf Ω tc Par) {i : ThreadId} (hi : kids Par (.thread i) = ∅) :
    owned Ω Par i = ∅ := by
  rw [kids_eq_empty] at hi
  refine eq_empty_iff_forall_not_mem.2 fun x hx => ?_
  rw [mem_owned] at hx
  suffices h : ∀ f : Fuel, ∀ x, Ω.fuelOf x = f → (get? Par x).isSome →
      Ω.ownerOf x = some i → False from h _ x rfl hx.1 hx.2
  intro f
  induction f using Ordinal.induction with
  | _ f ih =>
    intro x hf hx ho
    cases e : get? Par x with
    | none => simp [e] at hx
    | some p =>
      cases p with
      | thread j =>
        have hj := wf.thread x j e
        rw [ho] at hj
        cases hj
        exact hi x e
      | obl c =>
        obtain ⟨hoc, hlt⟩ := wf.obl x c e
        exact ih _ (hf ▸ hlt) c rfl (wf.par_obl e) (hoc.trans ho)

theorem congr (wf : ForestWf Ω tc Par) (hown : ∀ x, Ω'.ownerOf x = Ω.ownerOf x)
    (hfuel : ∀ x, Ω'.fuelOf x = Ω.fuelOf x) : ForestWf Ω' tc Par where
  par_live x := by
    rw [wf.par_live, Obligations.live_iff_ownerOf, Obligations.live_iff_ownerOf, hown]
  thread x i hx := (hown x).trans (wf.thread x i hx)
  obl x c hx := by rw [hown, hown, hfuel, hfuel]; exact wf.obl x c hx
  owner x i hx := wf.owner x i ((hown x).symm.trans hx)

theorem alloc_discharged (wf : ForestWf Ω tc Par) {k : OblId} (hk : get? Ω k = none) :
    ForestWf (insert Ω k .discharged) tc Par := by
  have hown : ∀ x, Obligations.ownerOf (insert Ω k .discharged) x = Ω.ownerOf x := fun x => by
    by_cases h : k = x
    · subst h; rw [Obligations.ownerOf_insert_discharged]; simp [Obligations.ownerOf, hk]
    · exact Obligations.ownerOf_insert_ne h
  have hfuel : ∀ x, Obligations.fuelOf (insert Ω k .discharged) x = Ω.fuelOf x := fun x => by
    by_cases h : k = x
    · subst h; rw [Obligations.fuelOf_insert_discharged]; simp [Obligations.fuelOf, hk]
    · exact Obligations.fuelOf_insert_ne h
  exact wf.congr hown hfuel

theorem alloc_obl (wf : ForestWf Ω tc Par) {k : OblId} {p : Parent} {a : Fuel} {i : ThreadId}
    (hk : get? Ω k = none) (hp : Ω.OwnedBelow p i a) (hi : i < tc) :
    ForestWf (insert Ω k (.assigned a i)) tc (insert Par k p) := by
  have hkPar : get? Par k = none := wf.none_of_none hk
  have hne : ∀ x, (get? Par x).isSome → k ≠ x := fun x hx e => by
    subst e; simp [hkPar] at hx
  constructor
  · intro x
    by_cases h : k = x
    · subst h; simp [get?_insert_eq, Obligations.live_insert_assigned]
    · rw [get?_insert_ne h, Obligations.live_insert_ne h]; exact wf.par_live x
  · intro x j hx
    by_cases h : k = x
    · subst h
      rw [get?_insert_eq rfl] at hx
      cases hx
      rw [Obligations.ownerOf_insert_assigned, show j = i from hp]
    · rw [get?_insert_ne h] at hx
      rw [Obligations.ownerOf_insert_ne h]
      exact wf.thread x j hx
  · intro x c hx
    by_cases h : k = x
    · subst h
      rw [get?_insert_eq rfl] at hx
      cases hx
      have hc : k ≠ c := hne c (wf.isSome_of_ownerOf hp.1)
      rw [Obligations.ownerOf_insert_ne hc, Obligations.fuelOf_insert_ne hc,
        Obligations.ownerOf_insert_assigned,
        Obligations.fuelOf_insert_assigned]
      exact hp
    · rw [get?_insert_ne h] at hx
      have hc : k ≠ c := hne c (wf.par_obl hx)
      rw [Obligations.ownerOf_insert_ne hc, Obligations.fuelOf_insert_ne hc,
        Obligations.ownerOf_insert_ne h,
        Obligations.fuelOf_insert_ne h]
      exact wf.obl x c hx
  · intro x j hx
    by_cases h : k = x
    · subst h
      rw [Obligations.ownerOf_insert_assigned] at hx
      cases hx
      exact hi
    · rw [Obligations.ownerOf_insert_ne h] at hx
      exact wf.owner x j hx

theorem discharge (wf : ForestWf Ω tc Par) {k : OblId} (hk : kids Par (.obl k) = ∅) :
    ForestWf (insert Ω k .discharged) tc (delete Par k) := by
  rw [kids_eq_empty] at hk
  constructor
  · intro x
    by_cases h : k = x
    · subst h; simp [get?_delete_eq, Obligations.not_live_insert_discharged]
    · rw [get?_delete_ne h, Obligations.live_insert_ne h]; exact wf.par_live x
  · intro x j hx
    by_cases h : k = x
    · subst h; simp [get?_delete_eq] at hx
    · rw [get?_delete_ne h] at hx
      rw [Obligations.ownerOf_insert_ne h]
      exact wf.thread x j hx
  · intro x c hx
    by_cases h : k = x
    · subst h; simp [get?_delete_eq] at hx
    · rw [get?_delete_ne h] at hx
      have hc : k ≠ c := fun e => by subst e; exact hk x hx
      rw [Obligations.ownerOf_insert_ne hc, Obligations.fuelOf_insert_ne hc,
        Obligations.ownerOf_insert_ne h,
        Obligations.fuelOf_insert_ne h]
      exact wf.obl x c hx
  · intro x j hx
    by_cases h : k = x
    · subst h; simp [Obligations.ownerOf_insert_discharged] at hx
    · rw [Obligations.ownerOf_insert_ne h] at hx
      exact wf.owner x j hx

theorem ownerOf_of_transGen (wf : ForestWf Ω tc Par) {k x : OblId}
    (hx : Relation.TransGen (ChildOf Par) x k) : Ω.ownerOf x = Ω.ownerOf k := by
  induction hx with
  | single h => exact (wf.obl _ _ h).1.symm
  | tail _ h ih => exact ih.trans (wf.obl _ _ h).1.symm

theorem subtree_owner (wf : ForestWf Ω tc Par) {k x : OblId} (hk : (get? Par k).isSome)
    (hx : x ∈ subtree Par k) : (get? Par x).isSome ∧ Ω.ownerOf x = Ω.ownerOf k := by
  rw [mem_subtree] at hx
  rcases hx with rfl | hx
  · exact ⟨hk, rfl⟩
  · exact ⟨transGen_childOf_isSome hx, wf.ownerOf_of_transGen hx⟩

/-! ### Physical steps -/

theorem prog (wf : ForestWf Ω tc Par) {i : ThreadId}
    (hp : Obligations.CondProgress (Obligation.CondOwner i) Ω Ω')
    (hown : ∀ x, (get? Par x).isSome → Ω'.ownerOf x = Ω.ownerOf x)
    (hpiece : ∀ x c, get? Par x = some (.obl c) → Ω.ownerOf x = some i →
      Ω'.fuelOf c < Ω'.fuelOf x) :
    ForestWf Ω' tc Par where
  par_live x := (wf.par_live x).trans (hp.live_iff x)
  thread x j hx := (hown x (by simp [hx])).trans (wf.thread x j hx)
  obl x c hx := by
    have hxs : (get? Par x).isSome := by simp [hx]
    have hcs := wf.par_obl hx
    obtain ⟨hoc, hlt⟩ := wf.obl x c hx
    refine ⟨by rw [hown x hxs, hown c hcs, hoc], ?_⟩
    by_cases ho : Ω.ownerOf x = some i
    · exact hpiece x c hx ho
    · rw [hp.fuelOf_of_ne ho, hp.fuelOf_of_ne (hoc ▸ ho)]
      exact hlt
  owner x j hx := by
    have hxs : (get? Par x).isSome :=
      wf.isSome_of_live ((hp.live_iff x).2 (Obligations.live_of_ownerOf hx))
    exact wf.owner x j ((hown x hxs).symm.trans hx)

/-- `prog` in the form used by the forest invariant: the piece of a node `x` of `i` below `c`
is the old fuel of `c`, and it is at most the new fuel of `x`. -/
theorem prog_piece (wf : ForestWf Ω tc Par) {i : ThreadId}
    (hp : Obligations.CondProgress (Obligation.CondOwner i) Ω Ω')
    (hown : ∀ x, (get? Par x).isSome → Ω'.ownerOf x = Ω.ownerOf x)
    (hpiece : ∀ x c, get? Par x = some (.obl c) → Ω.ownerOf x = some i →
      Ω.fuelOf c ≤ Ω'.fuelOf x) :
    ForestWf Ω' tc Par :=
  wf.prog hp hown fun x c hx ho =>
    Ordinal.lt_of_lt_of_le (hp.fuelOf_lt ((wf.obl x c hx).1.trans ho)) (hpiece x c hx ho)

/-! ### Moving a node -/

theorem reparent (wf : ForestWf Ω tc Par) {k : OblId} {p₂ : Parent} (hk : (get? Par k).isSome)
    (hlive : ∀ x, Ω.Live x ↔ Ω'.Live x)
    (hthread : ∀ x i, get? (insert Par k p₂) x = some (.thread i) → Ω'.ownerOf x = some i)
    (hobl : ∀ x c, get? (insert Par k p₂) x = some (.obl c) →
      Ω'.ownerOf c = Ω'.ownerOf x ∧ Ω'.fuelOf c < Ω'.fuelOf x)
    (hown : ∀ x i, Ω'.ownerOf x = some i → i < tc) :
    ForestWf Ω' tc (insert Par k p₂) where
  par_live x := by
    by_cases h : k = x
    · subst h; simp [get?_insert_eq, ← hlive, wf.live_of_isSome hk]
    · rw [get?_insert_ne h, wf.par_live, hlive]
  thread := hthread
  obl := hobl
  owner := hown

theorem move_same (wf : ForestWf Ω tc Par) {k : OblId} {p₂ : Parent} {t : ThreadId}
    (hk : (get? Par k).isSome) (ht : Ω.ownerOf k = some t)
    (hp₂ : Ω.OwnedBelow p₂ t (Ω.fuelOf k)) :
    ForestWf Ω tc (insert Par k p₂) := by
  refine wf.reparent hk (fun _ => Iff.rfl) (fun x i hx => ?_) (fun x c hx => ?_) wf.owner
  · by_cases h : k = x
    · subst h; rw [get?_insert_eq rfl] at hx; cases hx; exact (show i = t from hp₂) ▸ ht
    · rw [get?_insert_ne h] at hx; exact wf.thread x i hx
  · by_cases h : k = x
    · subst h; rw [get?_insert_eq rfl] at hx; cases hx; exact ⟨hp₂.1.trans ht.symm, hp₂.2⟩
    · rw [get?_insert_ne h] at hx; exact wf.obl x c hx

theorem move_up (wf : ForestWf Ω tc Par) {k x : OblId} {p : Parent}
    (hk : get? Par k = some p) (hx : get? Par x = some (.obl k)) :
    ForestWf Ω tc (insert Par x p) := by
  obtain ⟨hokx, hlt⟩ := wf.obl x k hx
  obtain ⟨t, ht⟩ := Obligations.ownerOf_of_live (wf.live_of_isSome (x := x) (by simp [hx]))
  refine wf.move_same (by simp [hx]) ht ?_
  cases p with
  | thread j => exact Option.some.inj ((wf.thread k j hk).symm.trans (hokx.trans ht))
  | obl q =>
    obtain ⟨hoqk, hlt'⟩ := wf.obl k q hk
    exact ⟨hoqk.trans (hokx.trans ht), Ordinal.lt_trans hlt' hlt⟩

end ForestWf

/-! ## Changing the owner of a set of nodes -/

/-- `Ω'` is `Ω` where all obligations of `S`, owned by `t`, have the new owner `j` and less
fuel. -/
def ChownRel (S : OblIds) (t j : ThreadId) (Ω Ω' : Obligations) : Prop :=
  (∀ x, x ∉ S → get? Ω' x = get? Ω x) ∧
  ∀ x, x ∈ S → ∃ a a', get? Ω x = some (.assigned a t) ∧ get? Ω' x = some (.assigned a' j) ∧
    a' < a

namespace ChownRel

variable {S : OblIds} {t j : ThreadId} {Ω Ω' : Obligations}

theorem empty (t j : ThreadId) (Ω : Obligations) : ChownRel ∅ t j Ω Ω :=
  ⟨fun _ _ => rfl, fun _ hx => (LawfulSet.mem_empty hx).elim⟩

theorem insert {x : OblId} {a a' : Fuel} (hx : x ∉ S) (h : ChownRel S t j Ω Ω')
    (hxa : get? Ω' x = some (.assigned a t)) (hlt : a' < a) :
    ChownRel ({x} ∪ S) t j Ω (Iris.Std.insert Ω' x (.assigned a' j)) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [LawfulSet.mem_union, LawfulSet.mem_singleton, not_or] at hy
    rw [get?_insert_ne (Ne.symm hy.1)]
    exact h.1 y hy.2
  · rw [LawfulSet.mem_union, LawfulSet.mem_singleton] at hy
    rcases hy with rfl | hy
    · exact ⟨a, a', (h.1 y hx) ▸ hxa, get?_insert_eq rfl, hlt⟩
    · have hne : x ≠ y := fun e => hx (e ▸ hy)
      obtain ⟨b, b', hb, hb', hlt'⟩ := h.2 y hy
      exact ⟨b, b', hb, by rw [get?_insert_ne hne]; exact hb', hlt'⟩

theorem noDischarge (h : ChownRel S t j Ω Ω') : Ω.NoDischarge Ω' := by
  intro x g hx
  by_cases hS : x ∈ S
  · obtain ⟨a, a', ha, ha', hlt⟩ := h.2 x hS
    rw [ha] at hx
    cases hx
    exact ⟨.assigned a' j, ha', .inr hlt⟩
  · exact ⟨g, (h.1 x hS).trans hx, .inl rfl⟩

theorem live (h : ChownRel S t j Ω Ω') (x : OblId) : Ω.Live x ↔ Ω'.Live x := by
  by_cases hS : x ∈ S
  · obtain ⟨a, a', ha, ha', _⟩ := h.2 x hS
    exact ⟨fun _ => ⟨a', j, ha'⟩, fun _ => ⟨a, t, ha⟩⟩
  · simp only [Obligations.Live, h.1 x hS]

theorem ownerOf_of_mem (h : ChownRel S t j Ω Ω') {x : OblId} (hx : x ∈ S) :
    Ω'.ownerOf x = some j := by
  obtain ⟨a, a', _, ha', _⟩ := h.2 x hx
  exact Obligations.ownerOf_eq ha'

theorem ownerOf_of_not_mem (h : ChownRel S t j Ω Ω') {x : OblId} (hx : x ∉ S) :
    Ω'.ownerOf x = Ω.ownerOf x := by
  simp only [Obligations.ownerOf, h.1 x hx]

theorem ownerOf_eq (h : ChownRel S t j Ω Ω') (x : OblId) :
    Ω'.ownerOf x = if x ∈ S then some j else Ω.ownerOf x := by
  split
  · exact h.ownerOf_of_mem ‹_›
  · exact h.ownerOf_of_not_mem ‹_›

theorem fuel_out (h : ChownRel S t j Ω Ω') {x : OblId} (hx : x ∉ S) :
    Ω'.fuelOf x = Ω.fuelOf x := by
  simp only [Obligations.fuelOf, h.1 x hx]

theorem fuel_in (h : ChownRel S t j Ω Ω') {x : OblId} (hx : x ∈ S) :
    Ω.ownerOf x = some t ∧ Ω'.fuelOf x < Ω.fuelOf x := by
  obtain ⟨a, a', ha, ha', hlt⟩ := h.2 x hx
  rw [Obligations.ownerOf_eq ha, Obligations.fuelOf_eq ha, Obligations.fuelOf_eq ha']
  exact ⟨rfl, hlt⟩

end ChownRel

namespace Forest

theorem owned_chown {S : OblIds} {t j : ThreadId} {Ω Ω' : Obligations} {Par : OblMap Parent}
    (h : ChownRel S t j Ω Ω') (hS : ∀ x, x ∈ S → (get? Par x).isSome) (i : ThreadId) :
    owned Ω' Par i =
      if i = j then S ∪ owned Ω Par i
      else if i = t then owned Ω Par i \ S
      else owned Ω Par i := by
  refine LawfulSet.ext fun x => ?_
  by_cases hx : x ∈ S
  · have ho := h.ownerOf_of_mem hx
    have hot := (h.fuel_in hx).1
    rw [mem_owned, ho]
    split
    · rename_i hij
      subst hij
      simp [LawfulSet.mem_union, hx, hS x hx]
    · rename_i hij
      split
      · simp [LawfulSet.mem_diff, hx, Ne.symm hij]
      · rename_i hit
        simp [hot, Ne.symm hij, Ne.symm hit]
  · have ho := h.ownerOf_of_not_mem hx
    rw [mem_owned, ho]
    split
    · simp [LawfulSet.mem_union, hx]
    · split
      · simp [LawfulSet.mem_diff, hx]
      · simp

end Forest

namespace ForestWf

variable {Ω Ω' : Obligations} {tc : Nat} {Par : OblMap Parent}

open Forest

/-- The whole subtree of `k` changes owner with `k`, since a node below an obligation has its
owner. -/
theorem move_cross (wf : ForestWf Ω tc Par) {k : OblId} {p₂ : Parent} {t j : ThreadId}
    (hk : (get? Par k).isSome) (ht : Ω.ownerOf k = some t) (htj : t ≠ j)
    (hp₂ : Ω.OwnedBy p₂ j) (hj : j < tc) (hrel : ChownRel (subtree Par k) t j Ω Ω')
    (hpk : ∀ q, p₂ = .obl q → Ω.fuelOf q < Ω'.fuelOf k)
    (hpx : ∀ x c, x ∈ subtree Par k → x ≠ k → get? Par x = some (.obl c) →
      Ω.fuelOf c ≤ Ω'.fuelOf x) :
    ForestWf Ω' tc (insert Par k p₂) := by
  have hSown : ∀ x, x ∈ subtree Par k → Ω.ownerOf x = some t := fun x hx =>
    (wf.subtree_owner hk hx).2.trans ht
  have hq : ∀ q, p₂ = .obl q → q ∉ subtree Par k := by
    rintro q rfl hqS
    have := (hSown q hqS).symm.trans hp₂
    cases this
    exact htj rfl
  refine wf.reparent hk hrel.live (fun x i hx => ?_) (fun x c hx => ?_) (fun x i hx => ?_)
  · by_cases h : k = x
    · subst h
      rw [get?_insert_eq rfl] at hx
      cases hx
      rw [hrel.ownerOf_of_mem (subtree_root Par k), show i = j from hp₂]
    · rw [get?_insert_ne h] at hx
      have hxS : x ∉ subtree Par k := fun hxS => by
        rcases subtree_inv hxS with e | ⟨c, hc, _⟩
        · exact h e.symm
        · rw [hx] at hc; cases hc
      rw [hrel.ownerOf_of_not_mem hxS]
      exact wf.thread x i hx
  · by_cases h : k = x
    · subst h
      rw [get?_insert_eq rfl] at hx
      cases hx
      have hcS := hq c rfl
      rw [hrel.ownerOf_of_not_mem hcS, hrel.ownerOf_of_mem (subtree_root Par k),
        hrel.fuel_out hcS]
      exact ⟨hp₂, hpk c rfl⟩
    · rw [get?_insert_ne h] at hx
      by_cases hxS : x ∈ subtree Par k
      · have hcS : c ∈ subtree Par k := by
          rcases subtree_inv hxS with e | ⟨c', hc', hc'S⟩
          · exact absurd e.symm h
          · rw [hx] at hc'; cases hc'; exact hc'S
        rw [hrel.ownerOf_of_mem hcS, hrel.ownerOf_of_mem hxS]
        exact ⟨rfl, Ordinal.lt_of_lt_of_le (hrel.fuel_in hcS).2
          (hpx x c hxS (fun e => h e.symm) hx)⟩
      · have hcS : c ∉ subtree Par k := fun hcS => hxS (subtree_closed hx hcS)
        rw [hrel.ownerOf_of_not_mem hcS, hrel.ownerOf_of_not_mem hxS, hrel.fuel_out hcS,
          hrel.fuel_out hxS]
        exact wf.obl x c hx
  · by_cases hxS : x ∈ subtree Par k
    · rw [hrel.ownerOf_of_mem hxS] at hx
      cases hx
      exact hj
    · rw [hrel.ownerOf_of_not_mem hxS] at hx
      exact wf.owner x i hx

end ForestWf

/-! ## Owned nodes, and an owner change within one thread -/

namespace ForestWf

variable {Ω : Obligations} {tc : Nat} {Par : OblMap Parent}

open Forest

theorem mem_owned_iff (wf : ForestWf Ω tc Par) {i : ThreadId} {x : OblId} :
    x ∈ owned Ω Par i ↔ Ω.ownerOf x = some i := by
  rw [mem_owned]
  exact ⟨And.right, fun h => ⟨wf.isSome_of_ownerOf h, h⟩⟩

theorem kids_obl_isSome (wf : ForestWf Ω tc Par) {q : OblId} {x : OblId}
    (hx : x ∈ kids Par (.obl q)) : (get? Par q).isSome :=
  wf.par_obl (mem_kids.1 hx)

end ForestWf

namespace ChownRel

variable {S : OblIds} {t j : ThreadId} {Ω Ω' : Obligations}

theorem isSome_iff (h : ChownRel S t j Ω Ω') (x : OblId) :
    (get? Ω' x).isSome ↔ (get? Ω x).isSome := by
  by_cases hS : x ∈ S
  · obtain ⟨a, a', ha, ha', _⟩ := h.2 x hS
    simp [ha, ha']
  · rw [h.1 x hS]

theorem ownerOf_self {i : ThreadId} (h : ChownRel S i i Ω Ω') (x : OblId) :
    Ω'.ownerOf x = Ω.ownerOf x := by
  by_cases hS : x ∈ S
  · rw [h.ownerOf_of_mem hS, (h.fuel_in hS).1]
  · exact h.ownerOf_of_not_mem hS

theorem condProgress {i : ThreadId} (h : ChownRel S i i Ω Ω')
    (hS : ∀ x, Ω.ownerOf x = some i → x ∈ S) :
    Obligations.CondProgress (Obligation.CondOwner i) Ω Ω' := by
  have hrel : ∀ x, (get? Ω x = none ∧ get? Ω' x = none) ∨ ∃ g g', get? Ω x = some g ∧
      get? Ω' x = some g' ∧
        ((Obligation.CondOwner i x g ∧ Obligation.Step g g') ∨
          (¬Obligation.CondOwner i x g ∧ g = g')) ∧
        Obligation.Keep g g' := by
    intro x
    by_cases hxS : x ∈ S
    · obtain ⟨a, a', ha, ha', hlt⟩ := h.2 x hxS
      exact .inr ⟨_, _, ha, ha', .inl ⟨rfl, .inl hlt⟩, trivial⟩
    · rw [h.1 x hxS]
      cases e : get? Ω x with
      | none => exact .inl ⟨rfl, rfl⟩
      | some g =>
        refine .inr ⟨g, g, rfl, rfl, .inr ⟨fun hc => hxS (hS x ?_), rfl⟩, Obligation.keep_refl g⟩
        cases g with
        | assigned a t => cases hc; exact Obligations.ownerOf_eq e
        | discharged => exact hc.elim
  refine ⟨MapForall2.intro fun x => ?_, MapForall2.intro fun x => ?_⟩
  · rcases hrel x with h₀ | ⟨g, g', e, e', hr, _⟩
    · exact .inl h₀
    · exact .inr ⟨g, g', e, e', hr⟩
  · rcases hrel x with h₀ | ⟨g, g', e, e', _, hk⟩
    · exact .inl h₀
    · exact .inr ⟨g, g', e, e', hk⟩

end ChownRel

end Lantana.Model
