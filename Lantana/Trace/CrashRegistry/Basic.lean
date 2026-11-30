/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormulaRules
public import Lantana.BaseLogic.LaterPersistent
public import Lantana.BaseLogic.BigOp
public import Iris.Instances.Lib.GhostVar

/-! # The crash registry: definitions, opening, starting and the guarantee

A crash registry is one "always" formula per group of threads that one step can crash together.
Its content holds, while the group is live, the nodes of its member threads and, for every
promise made below them, the registry's half of the promise's assignment, its children and its
layer, with the persistent part of the promise's until; or, once the group has crashed, the dead
state of the group's specification `Spec`.

A group's readings `Readings`, which do not mention the ghost state, read the two sides of its
promises, its link and its dead state, and give the reading of its registry (`Readings.spec`).
Its `Spec` extends them with the namespace, the layers, and the link and the dead state, each
with the guarantee of its reading.

A promise is an obligation with "`P` until `Q`", for formulas of its maker's choice that the
registry hides; its tag fixes the readings of the two sides. The registry tracks its forest
with two kinds of ghost records: `own γ k t p`, the tag and the parent of promise `k`, and
`kids γ p K`, the children of the node `p` (a member thread or a promise). The members are the
threads with a node; their record `members γ js` is exact and in halves, one in the registry and
one with whoever may change the membership or crash the group. A member that has ended has no
children's record, and the registry holds no node for it. The link `S.link tags`
ties the registered tags to the state; it is handed out when the registry is opened
(`registry_acc`) and taken back when it is closed.

The content opens without a later credit: its timeless part `core` comes out of the later, and
the persistent parts of the untils, indexed by the monotone log of every promise ever
registered, stay under it (`later_exists_auth_own`).

`Wf` is the bookkeeping of the records. It gives the three side conditions of the forest rule
(`Wf.thread_kids_subset`, `Wf.obl_kids_subset`, `Wf.covered`), `nodes_split` turns the nodes
into the shape of that rule, and the operations preserve it (`Wf.insert_promise`,
`Wf.delete_promise`, `Wf.move`, `Wf.insert_thread`, `Wf.delete_thread`). `alloc` and
`register` start a group, `guar_content` is the guarantee of the content, `layer_lookup` and
`kids_lend` are two operations without bookkeeping.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrSpec Lantana.TrProp

/-- A member of a crash registry: a thread, in a type of its own so that the record of the
members has a camera of its own. -/
structure CrashRegistry.Member where
  /-- The member's thread. -/
  thread : ThreadId

/-- The cameras of crash registries with tags `Tag`: the members, the records of the promises
(their tags and parents) and the log of the registered promises with their tags. The children's
records use the model's camera of children maps. -/
class CrashRegistryG (GF : BundledGFunctors) (Tag : Type) where
  [memberG : GhostVarG GF (List CrashRegistry.Member)]
  [recordG : GhostMapG GF OblId (Tag × Parent) OblMap]
  [logG : MonoListG GF (OblId × Tag)]

attribute [reducible, instance] CrashRegistryG.memberG CrashRegistryG.recordG CrashRegistryG.logG

namespace CrashRegistry

/-! ## What a group fixes -/

section Readings
variable {Expr State Event : Type} {GF : BundledGFunctors}

variable (Expr State Event) in
/-- The readings of a group: of the two sides of a promise with each tag, of the link, and of
the dead state. -/
structure Readings (Tag : Type) where
  /-- The reading of the left side of a promise with tag `t`. -/
  left : Tag → TrSpec Expr State Event GF
  /-- The reading of the right side of a promise with tag `t`. -/
  goal : Tag → TrSpec Expr State Event GF
  /-- The reading of the link at the registered tags. -/
  linkSpec : OblMap Tag → TrSpec Expr State Event GF
  /-- The reading of the dead state. -/
  deadSpec : TrSpec Expr State Event GF

variable {Tag : Type}

/-- The reading of a group's registry: for some registered tags, the link's reading and, for
each registered promise, the until of its tag's readings; or the dead state's reading. -/
def Readings.spec (G : Readings Expr State Event (GF := GF) Tag) : TrSpec Expr State Event GF :=
  (TrSpec.exists fun tags : OblMap Tag => G.linkSpec tags ∧ₛ
     TrSpec.forall fun k : OblId => TrSpec.forall fun t : Tag =>
       ⌜get? tags k = some t⌝ₛ →ₛ (G.left t Uₛ G.goal t)) ∨ₛ G.deadSpec

end Readings

variable {Expr State Event Val : Type} {GF : BundledGFunctors} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]

variable (Expr State Event) in
/-- What a group fixes: its readings, its namespace, the layer of a promise with each tag, the
link between the registered tags and the state, and the dead state, each with the guarantee of
its reading. -/
structure Spec (Tag : Type) extends Readings Expr State Event (GF := GF) Tag where
  /-- The namespace of the group: the registry's invariant and the promises' are below it. -/
  N : Namespace
  /-- The layer of a promise with tag `t`. -/
  layer : Tag → Layer
  /-- What ties the registered tags to the state. -/
  link : OblMap Tag → IProp GF
  guar_link : ∀ tags, ⊢ link tags ⊨ₜ linkSpec tags
  /-- What is left once the group has crashed. -/
  dead : IProp GF
  guar_dead : ⊢ dead ⊨ₜ deadSpec
  [dead_persistent : Persistent dead]
  [dead_timeless : Timeless dead]
  [link_timeless : ∀ tags, Timeless (link tags)]

attribute [instance] Spec.dead_persistent Spec.dead_timeless Spec.link_timeless

variable {Tag : Type}

/-- The namespace of the registry's invariant. -/
abbrev Spec.regN (S : Spec Expr State Event (GF := GF) Tag) : Namespace := S.N.@"reg"

/-- The namespace below which the promises' invariants lie, `S.oblN.@k` for promise `k`. -/
abbrev Spec.oblN (S : Spec Expr State Event (GF := GF) Tag) : Namespace := S.N.@"obl"

theorem Spec.regN_subset (S : Spec Expr State Event (GF := GF) Tag) {E : CoPset}
    (hN : ↑S.N ⊆ E) : ↑S.regN ⊆ E :=
  nclose_subseteq' _ hN

theorem Spec.oblN_subset_diff (S : Spec Expr State Event (GF := GF) Tag) {E : CoPset}
    (hN : ↑S.N ⊆ E) : ↑S.oblN ⊆ E \ ↑S.regN := fun p hp =>
  LawfulSet.mem_diff.2 ⟨nclose_subseteq' _ hN p hp,
    fun hr => ndot_ne_disjoint S.N (by decide : "obl" ≠ "reg") p ⟨hp, hr⟩⟩

theorem Spec.oblN_ndot_subset_diff (S : Spec Expr State Event (GF := GF) Tag) {E : CoPset}
    (hN : ↑S.N ⊆ E) (k : OblId) : ↑(S.oblN.@k) ⊆ E \ ↑S.regN := fun p hp =>
  S.oblN_subset_diff hN p (nclose_subseteq _ k p hp)

/-! ## Ghost state -/

/-- The ghost names of a registry. -/
structure Names where
  /-- The record of the members. -/
  memberName : GName
  /-- The ghost map of the promises' records: their tags and parents. -/
  recordName : GName
  /-- The ghost map of the nodes' children's records. -/
  kidsName : GName
  /-- The monotone log of the registered promises with their tags. -/
  logName : GName

section Records
variable [GhostVarG GF (List Member)]

/-- Half of the record of the members, the threads whose nodes the registry holds. The registry
holds the other half: the holder of this one knows the members exactly, and with it a member is
added, a member ends, or the group is crashed. -/
def members (γ : Names) (js : List ThreadId) : IProp GF :=
  γ.memberName ↪VAR{.own (Qp.half 1)} (js.map Member.mk)

instance members_timeless (γ : Names) (js : List ThreadId) :
    Timeless (members (GF := GF) γ js) := by
  unfold members; infer_instance

/-- The two halves of the record of the members agree. -/
theorem members_agree (γ : Names) (js js' : List ThreadId) :
    members (GF := GF) γ js ⊢ members γ js' -∗ ⌜js = js'⌝ := by
  unfold members
  iintro H₁ H₂
  ihave %h := ghost_var_agree _ _ _ _ _ $$ H₁ H₂
  ipureintro
  simpa [List.map_map, Function.comp_def] using congrArg (List.map Member.thread) h

/-- With both halves, the record of the members changes. -/
theorem members_update (γ : Names) (js js' : List ThreadId) :
    members (GF := GF) γ js ⊢ members γ js ==∗ members γ js' ∗ members γ js' := by
  unfold members
  iintro H₁ H₂
  imod ghost_var_update_halves (js'.map Member.mk) _ _ _ $$ H₁ H₂ with ⟨H₁, H₂⟩
  imodintro
  iframe H₁ H₂

/-- A new record of the members, in halves. -/
theorem members_alloc (js : List ThreadId) :
    ⊢@{IProp GF} |==> ∃ γm : GName, (γm ↪VAR{.own (Qp.half 1)} (js.map Member.mk)) ∗
      (γm ↪VAR{.own (Qp.half 1)} (js.map Member.mk)) := by
  imod ghost_var_alloc (js.map Member.mk) with ⟨%γm, H⟩
  imodintro
  iexists γm
  have h := ghost_var_split (GF := GF) γm (js.map Member.mk) (Qp.half 1) (Qp.half 1)
  rw [Qp.half_add_half] at h
  iapply h $$ H

end Records

/-- The record of the children of node `p`, a member thread or a promise, as `K` (exclusive).
It is not the model's `Par.kids p K`, which the registry holds: it says what that is, and is
the right to change it. -/
def kids (γ : Names) (p : Parent) (K : OblIds) : IProp GF :=
  ghost_map_elem γ.kidsName (DFrac.own 1) p K

/-- The authoritative map of the children's records. -/
def kidsAuth (γ : Names) (C : ParentMap OblIds) : IProp GF :=
  ghost_map_auth γ.kidsName (DFrac.own 1) C

instance kids_timeless (γ : Names) (p : Parent) (K : OblIds) :
    Timeless (kids (GF := GF) γ p K) := by
  unfold kids; infer_instance

instance kidsAuth_timeless (γ : Names) (C : ParentMap OblIds) :
    Timeless (kidsAuth (GF := GF) γ C) := by
  unfold kidsAuth; infer_instance

variable [CrashRegistryG GF Tag]

/-- The record of promise `k`: its tag `t` and its parent `p` (exclusive). -/
def own (γ : Names) (k : OblId) (t : Tag) (p : Parent) : IProp GF :=
  ghost_map_elem γ.recordName (DFrac.own 1) k (t, p)

/-- The authoritative map of the promises' records. -/
def recordAuth (γ : Names) (R : OblMap (Tag × Parent)) : IProp GF :=
  ghost_map_auth γ.recordName (DFrac.own 1) R

/-- The authoritative log of every promise registered, with its tag. -/
def logAuth (γ : Names) (l : List (OblId × Tag)) : IProp GF :=
  MonoList.auth_own γ.logName (.own 1) l

instance own_timeless (γ : Names) (k : OblId) (t : Tag) (p : Parent) :
    Timeless (own (GF := GF) γ k t p) := by
  unfold own; infer_instance

instance recordAuth_timeless (γ : Names) (R : OblMap (Tag × Parent)) :
    Timeless (recordAuth (GF := GF) γ R) := by
  unfold recordAuth; infer_instance

instance logAuth_timeless (γ : Names) (l : List (OblId × Tag)) :
    Timeless (logAuth (GF := GF) γ l) := by
  unfold logAuth; infer_instance

/-- The persistent part of promise `k` with tag `t` and the formulas `P`, `Q`: its until, read
with the tag's readings, in the namespace `S.oblN.@k`. -/
def promisePers (S : Spec Expr State Event (GF := GF) Tag) (k : OblId) (t : Tag)
    (P Q : IProp GF) : IProp GF :=
  untilIGuarPers (S.oblN.@k) k P Q (S.left t) (S.goal t)

instance promisePers_persistent (S : Spec Expr State Event (GF := GF) Tag) (k : OblId) (t : Tag)
    (P Q : IProp GF) : Persistent (promisePers S k t P Q) := by
  unfold promisePers; infer_instance

/-! ## The bookkeeping -/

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

/-- The records describe one forest below the nodes: the children recorded below a node are
registered promises whose recorded parent is that node; every registered promise is among the
recorded children of its parent; a promise has a node exactly when it is registered; a thread
has a node exactly when it is a member; and every registered promise is in the log with its
tag. -/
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
  -- no promise has `k` as parent, `k` being a leaf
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

/-! ## The registry -/

/-- What the registry holds of a node besides its children: a member thread's running handle. -/
def nodeHandle : Parent → IProp GF
  | .thread j => thActive j
  | .obl _ => iprop(emp)

instance nodeHandle_timeless (p : Parent) : Timeless (nodeHandle (GF := GF) p) := by
  cases p <;> unfold nodeHandle <;> infer_instance

/-- The timeless part of a live registry at the tags `tags`, for the log `l`: half of the record
of the members,
the authoritative records, the nodes (the children and the handle of each member that has not
ended, the children of each registered promise) and, for each registered promise, the registry's
half of its assignment and its layer. -/
def core (S : Spec Expr State Event (GF := GF) Tag) (γ : Names) (tags : OblMap Tag)
    (l : List (OblId × Tag)) : IProp GF :=
  iprop(∃ (js : List ThreadId) (R : OblMap (Tag × Parent)) (C : ParentMap OblIds),
    ⌜Wf js R C l ∧ tagsOf R = tags⌝ ∗ members γ js ∗ recordAuth γ R ∗ kidsAuth γ C ∗
    ([∗map] p ↦ K ∈ C, Par.kids p K ∗ nodeHandle p) ∗
    ([∗map] k ↦ x ∈ R, Obl.assigned k (Qp.half 1) ∗ Wit.layer k (S.layer x.1)))

instance core_timeless (S : Spec Expr State Event (GF := GF) Tag) (γ : Names) (tags : OblMap Tag)
    (l : List (OblId × Tag)) : Timeless (core S γ tags l) := by
  unfold core
  refine @exists_timeless _ _ _ _ fun js => @exists_timeless _ _ _ _ fun R =>
    @exists_timeless _ _ _ _ fun C => ?_
  have : Timeless ([∗map] p ↦ K ∈ C, iprop(Par.kids p K ∗ nodeHandle p) : IProp GF) :=
    BigSepM.bigSepM_timeless fun _ => inferInstance
  have : Timeless ([∗map] k ↦ x ∈ R,
      iprop(Obl.assigned k (Qp.half 1) ∗ Wit.layer k (S.layer x.1)) : IProp GF) :=
    BigSepM.bigSepM_timeless fun _ => inferInstance
  infer_instance

/-- The registry of a live group at the registered tags `tags`: the log, the timeless part, and
the persistent part of every promise of the log. -/
def live (S : Spec Expr State Event (GF := GF) Tag) (γ : Names) (tags : OblMap Tag) : IProp GF :=
  iprop(∃ l, logAuth γ l ∗ core S γ tags l ∗ [∗list] x ∈ l, ∃ P Q, promisePers S x.1 x.2 P Q)

/-- The opened registry: `live` with the persistent parts under the later of the opening. -/
def opened (S : Spec Expr State Event (GF := GF) Tag) (γ : Names) (tags : OblMap Tag) :
    IProp GF :=
  iprop(∃ l, logAuth γ l ∗ core S γ tags l ∗ ▷ [∗list] x ∈ l, ∃ P Q, promisePers S x.1 x.2 P Q)

/-- The content of the registry's invariant: the live registry with the link at its tags, or the
dead state. -/
def content (S : Spec Expr State Event (GF := GF) Tag) (γ : Names) : IProp GF :=
  iprop((∃ tags, live S γ tags ∗ S.link tags) ∨ S.dead)

/-- The reading of the content: the reading of the group's readings. -/
def spec (S : Spec Expr State Event (GF := GF) Tag) : TrSpec Expr State Event GF :=
  S.toReadings.spec

/-- The registry: its content in an "always" formula, read as `spec S`. -/
def registry (S : Spec Expr State Event (GF := GF) Tag) (γ : Names) : IProp GF :=
  alwaysIGuar S.regN (content S γ) (spec S)

instance registry_persistent (S : Spec Expr State Event (GF := GF) Tag) (γ : Names) :
    Persistent (registry S γ) := by
  unfold registry; infer_instance

/-! ## The nodes in the shape of the forest rule -/

omit [CrashRegistryG GF Tag] in
/-- The nodes as the forest rule takes them: the thread nodes as a list, with their handles, and
the children of the registered promises. -/
theorem nodes_split {js : List ThreadId} {R : OblMap (Tag × Parent)} {C : ParentMap OblIds}
    {l : List (OblId × Tag)} (hwf : Wf js R C l) :
    ([∗map] p ↦ K ∈ C, Par.kids p K ∗ nodeHandle p) ⊢@{IProp GF}
      ([∗list] j ∈ nodeThreads C, thActive j ∗ thKids j (kidsOf C (.thread j))) ∗
      [∗map] k ↦ _x ∈ R, oblKids k (kidsOf C (.obl k)) := by
  let Ψt : ThreadId → IProp GF := fun j => iprop(thActive j ∗ thKids j (kidsOf C (.thread j)))
  let Ψo : OblId → IProp GF := fun k => oblKids k (kidsOf C (.obl k))
  let ks := (FiniteMap.toList C).map Prod.fst
  -- each node is its thread part and its promise part
  have hsplit : ([∗map] p ↦ K ∈ C, iprop(Par.kids p K ∗ nodeHandle p)) ⊢
      ([∗list] p ∈ ks, (threadOf p).elim iprop(emp) Ψt) ∗
      [∗list] p ∈ ks, (oblOf p).elim iprop(emp) Ψo := by
    rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map]
    refine .trans ?_ BigSepL.bigSepL_sep_eqv.1
    refine BigSepL.bigSepL_mono fun {_ pK} hpK => ?_
    obtain ⟨p, K⟩ := pK
    have hK : get? C p = some K := toList_get.1 (List.mem_of_getElem? hpK)
    cases p with
    | thread j =>
      simp only [threadOf, oblOf, Option.elim, nodeHandle, Ψt, kidsOf_of_get? hK]
      exact sep_comm.1.trans sep_emp.2
    | obl k =>
      simp only [threadOf, oblOf, Option.elim, nodeHandle, Ψo, kidsOf_of_get? hK]
      exact sep_emp.1.trans emp_sep.2
  -- the promise nodes are those of the registered promises
  have hperm : (ks.filterMap oblOf).Perm ((FiniteMap.toList R).map Prod.fst) := by
    refine (List.perm_ext_iff_of_nodup ?_ (toList_noDupKeys (m := R))).2 fun k => ?_
    · refine List.Nodup.filterMap ?_ (toList_noDupKeys (m := C))
      intro p p' k h h'
      cases p <;> cases p' <;> simp only [oblOf, Option.some.injEq, reduceCtorEq] at h h'
      subst h h'
      rfl
    · rw [List.mem_filterMap, List.mem_map]
      constructor
      · rintro ⟨p, hp, hk⟩
        obtain ⟨⟨p', K⟩, hpK, rfl⟩ := List.mem_map.1 hp
        cases p' with
        | thread _ => cases hk
        | obl k' =>
          obtain rfl : k' = k := Option.some.inj hk
          obtain ⟨x, hx⟩ := (hwf.obl_iff k').1 ⟨K, toList_get.1 hpK⟩
          exact ⟨(k', x), toList_get.2 hx, rfl⟩
      · rintro ⟨⟨k', x⟩, hkx, rfl⟩
        obtain ⟨K, hK⟩ := (hwf.obl_iff k').2 ⟨x, toList_get.1 hkx⟩
        exact ⟨.obl k', List.mem_map.2 ⟨(.obl k', K), toList_get.2 hK, rfl⟩, rfl⟩
  refine hsplit.trans (sep_mono ?_ ?_)
  · exact (BiEntails.of_eq (BigSepL.bigSepL_filterMap threadOf (Φ := Ψt) (l := ks))).2
  · refine (BiEntails.of_eq (BigSepL.bigSepL_filterMap oblOf (Φ := Ψo) (l := ks))).2.trans ?_
    refine (BigSepL.bigSepL_perm hperm).1.trans ?_
    rw [BigSepL.bigSepL_map]
    exact .rfl

/-! ## Opening and closing -/

section Opening
variable {S : Spec Expr State Event (GF := GF) Tag} {γ : Names} {E : CoPset}

/-- The content under a later: the opened registry with the link, or the dead state, under `◇`. -/
theorem later_content_elim :
    ▷ content S γ ⊢ ◇ ((∃ tags, opened S γ tags ∗ S.link tags) ∨ S.dead) := by
  unfold content
  refine later_or.1.trans (or_elim ?_ (timeless_except0.1.trans (except0_mono or_intro_r)))
  refine .trans ?_ (except0_mono or_intro_l)
  have h := later_exists_auth_own γ.logName (.own 1)
    (fun l => iprop(∃ tags, core S γ tags l ∗ S.link tags))
    (fun x : OblId × Tag => iprop(∃ P Q, promisePers S x.1 x.2 P Q))
  refine .trans ?_ (h.trans (except0_mono ?_))
  · refine later_mono ?_
    unfold live logAuth
    iintro ⟨%tags, ⟨%l, Ha, Hc, Hb⟩, Hl⟩
    iexists l
    iframe Ha Hb
    iexists tags
    iframe Hc Hl
  · unfold opened logAuth
    iintro ⟨%l, Ha, ⟨%tags, Hc, Hl⟩, Hb⟩
    iexists tags
    iframe Hl
    iexists l
    iframe Ha Hc Hb

/-- The opened registry with the link, or the dead state, is the content under a later. -/
theorem later_content_intro :
    ((∃ tags, opened S γ tags ∗ S.link tags) ∨ S.dead) ⊢ ▷ content S γ := by
  unfold content opened live
  iintro (⟨%tags, ⟨%l, Ha, Hc, Hb⟩, Hl⟩ | #HD)
  · inext
    ileft
    iexists tags
    iframe Hl
    iexists l
    iframe Ha Hc Hb
  · inext
    iright
    iexact HD

/-- The registry opened without a later credit: the opened registry with the link at its tags,
or the dead state; the closing takes either. -/
theorem registry_acc (hN : ↑S.regN ⊆ E) :
    registry S γ ⊢ |={E, E \ ↑S.regN}=>
      ((∃ tags, opened S γ tags ∗ S.link tags) ∨ S.dead) ∗
      (((∃ tags, opened S γ tags ∗ S.link tags) ∨ S.dead) ={E \ ↑S.regN, E}=∗ True) := by
  unfold registry
  iintro #R
  imod alwaysIGuar_acc hN $$ R with ⟨HC, Hclose⟩
  imod later_content_elim $$ HC with HC
  imodintro
  iframe HC
  iintro H
  iapply Hclose
  iapply later_content_intro $$ H

end Opening

/-! ## The guarantee -/

section Guarantee
variable {S : Spec Expr State Event (GF := GF) Tag} {γ : Names}

/-- The live registry gives, for each registered tag, the whole until of the promise. -/
theorem live_untils {tags : OblMap Tag} :
    live S γ tags ⊢ ∀ k t, ⌜get? tags k = some t⌝ →
      ∃ P Q : IProp GF, untilIGuar (S.oblN.@k) k 1 P Q (S.left t) (S.goal t) := by
  unfold live core
  iintro ⟨%l, -, ⟨%js, %R, %C, %⟨hwf, htags⟩, -, -, -, -, HR⟩, #HB⟩
  iintro %k %t %hk
  subst htags
  rw [get?_tagsOf] at hk
  obtain ⟨⟨t', p⟩, hkR, ht⟩ := Option.map_eq_some_iff.1 hk
  cases ht
  icases BigSepM.bigSepM_lookup (Φ := fun k x => iprop(Obl.assigned k (Qp.half 1) ∗
    Wit.layer k (S.layer x.1))) hkR $$ HR with ⟨Oa, -⟩
  ihave #U := BigSepL.bigSepL_mem (Φ := fun x : OblId × Tag => iprop(∃ P Q,
    promisePers S x.1 x.2 P Q)) (hwf.mem_log k _ p hkR) $$ HB
  icases U with ⟨%P, %Q, #U⟩
  iexists P, Q
  iapply untilIGuar_join $$ Oa
  unfold promisePers
  iexact U

/-- The content of the registry guarantees its reading. -/
theorem guar_content : ⊢ content S γ ⊨ₜ spec S := by
  unfold content spec Readings.spec
  iapply guar_or $$ [] []
  · iapply guar_exists
    iintro %tags
    iapply guar_mono (P := iprop(S.link tags ∗ live S γ tags)) $$ []
    · imodintro
      iintro ⟨Hl, Hk⟩
      iframe Hl Hk
    iapply guar_sep $$ [] []
    · iapply S.guar_link tags
    iapply guar_mono (P := iprop(∀ k t, ⌜get? tags k = some t⌝ →
        ∃ P Q : IProp GF, untilIGuar (S.oblN.@k) k 1 P Q (S.left t) (S.goal t))) $$ []
    · imodintro
      iapply live_untils
    iapply guar_forall
    iintro %k
    iapply guar_forall
    iintro %t
    iapply guar_imp
    iapply guar_exists_ghost
    iintro %P
    iapply guar_exists_ghost
    iintro %Q
    iapply guar_untilIGuar
  · iapply S.guar_dead

end Guarantee

/-! ## Starting a group -/

section Start
variable {S : Spec Expr State Event (GF := GF) Tag} {γ : Names} {E : CoPset}

omit [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF] [CrashRegistryG GF Tag] in
/-- The nodes of distinct threads: their list has no duplicate. -/
theorem nodup_of_nodes (js : List ThreadId) :
    ([∗list] j ∈ js, thActive j ∗ thKids j ∅) ⊢@{IProp GF} ⌜js.Nodup⌝ := by
  induction js with
  | nil => exact pure_intro List.nodup_nil
  | cons j js ih =>
    iintro ⟨⟨-, Hk⟩, Hjs⟩
    by_cases hj : j ∈ js
    · icases BigSepL.bigSepL_mem (Φ := fun j => iprop(thActive j ∗ thKids j ∅)) hj $$ Hjs
        with ⟨-, Hk'⟩
      iexfalso
      iapply Par.kids_excl (.thread j) _ _ $$ Hk Hk'
    · icases ih $$ Hjs with %hjs
      ipureintro
      exact List.nodup_cons.2 ⟨hj, hjs⟩

omit [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF] [CrashRegistryG GF Tag] in
/-- A big separating conjunction over the first members' children's records. -/
theorem bigSepM_initKids {PROP : Type _} [BI PROP] {js : List ThreadId} (hjs : js.Nodup)
    (Φ : Parent → OblIds → PROP) :
    ([∗map] p ↦ K ∈ initKids js, Φ p K) ⊣⊢ [∗list] j ∈ js, Φ (.thread j) ∅ := by
  induction js with
  | nil => exact BigSepM.bigSepM_empty
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.1 hjs
    have hfresh : get? (initKids js) (.thread j) = none :=
      get?_initKids_eq_none fun j' hj' h => hj (Parent.thread.inj h ▸ hj')
    exact (BigSepM.bigSepM_insert hfresh).trans (sep_congr .rfl (ih hjs))

/-- A registry in hand, not yet registered: no promise, the members `js` with their nodes, the
caller's half of the record of the members, and each member's children's record. -/
theorem alloc (js : List ThreadId) :
    ([∗list] j ∈ js, thActive j ∗ thKids j ∅) ⊢ |==> ∃ γ, opened S γ ∅ ∗ members γ js ∗
      [∗list] j ∈ js, kids γ (.thread j) ∅ := by
  iintro Hjs
  icases persistent_entails_left (nodup_of_nodes js) $$ Hjs with ⟨Hjs, %hjs⟩
  imod members_alloc (GF := GF) js with ⟨%γm, Hm₁, Hm₂⟩
  imod ghost_map_alloc_empty (GF := GF) (K := OblId) (V := Tag × Parent) (H := OblMap)
    with ⟨%γr, Hr⟩
  imod ghost_map_alloc (GF := GF) (initKids js) with ⟨%γc, Hc, Hks⟩
  imod MonoList.own_alloc (GF := GF) ([] : List (OblId × Tag)) with ⟨%γl, Hl, -⟩
  imodintro
  iexists ⟨γm, γr, γc, γl⟩
  isplitr [Hm₂ Hks]
  · unfold opened core
    iexists []
    unfold logAuth
    iframe Hl
    isplitl
    · iexists js, ∅, initKids js
      isplitr
      · ipureintro
        exact ⟨Wf.init, tagsOf_empty⟩
      unfold members recordAuth kidsAuth
      iframe Hm₁ Hr Hc
      isplitl [Hjs]
      · iapply (bigSepM_initKids hjs (fun p K => iprop(Par.kids p K ∗ nodeHandle p))).2
        iapply BigSepL.bigSepL_mono ?_ $$ Hjs
        intro _ j _
        exact sep_comm.1
      · iapply BigSepM.bigSepM_empty.2
        iempintro
    · inext
      iapply BigSepL.bigSepL_nil.2
      iempintro
  · unfold members
    iframe Hm₂
    unfold kids
    iapply (bigSepM_initKids hjs (fun p K => ghost_map_elem γc (DFrac.own 1) p K)).1 $$ Hks

/-- Registering an opened registry with the link at its tags. -/
theorem register {tags : OblMap Tag} :
    opened S γ tags ⊢ S.link tags -∗ |={E}=>m registry S γ := by
  iintro Ho Hl
  unfold registry
  iapply alwaysIGuar_alloc $$ [] [Ho Hl]
  · inext
    iapply guar_content
  · iapply later_content_intro
    ileft
    iexists tags
    iframe Ho Hl

end Start

/-! ## Two operations without bookkeeping -/

section Operations
variable {S : Spec Expr State Event (GF := GF) Tag} {γ : Names} {tags : OblMap Tag}

/-- The layer of a registered promise, from its tag. -/
theorem layer_lookup {k : OblId} {t : Tag} (hk : get? tags k = some t) :
    opened S γ tags ⊢ opened S γ tags ∗ Wit.layer k (S.layer t) := by
  refine persistent_entails_left ?_
  unfold opened core
  iintro ⟨%l, -, ⟨%js, %R, %C, %⟨hwf, htags⟩, -, -, -, -, HR⟩, -⟩
  subst htags
  rw [get?_tagsOf] at hk
  obtain ⟨⟨t', p⟩, hkR, ht⟩ := Option.map_eq_some_iff.1 hk
  cases ht
  icases BigSepM.bigSepM_lookup (Φ := fun k x => iprop(Obl.assigned k (Qp.half 1) ∗
    Wit.layer k (S.layer x.1))) hkR $$ HR with ⟨-, H⟩
  iexact H

/-- Lending the children of a node by its children's record, which stays with the caller: the
model's children predicate out, and back unchanged. -/
theorem kids_lend {p : Parent} {K : OblIds} :
    opened S γ tags ⊢ kids γ p K -∗
      Par.kids p K ∗ (Par.kids p K -∗ opened S γ tags ∗ kids γ p K) := by
  unfold opened core
  iintro ⟨%l, Hlog, ⟨%js, %R, %C, %hwf, Hm, HR, HC, HN, HP⟩, HB⟩ Hk
  unfold kids kidsAuth
  icases ghost_map_lookup $$ HC Hk with %hK
  icases (BigSepM.bigSepM_lookup_acc (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p))
    hK).1 $$ HN with ⟨⟨Kp, Hh⟩, HN⟩
  iframe Kp
  iintro Kp
  iframe Hk
  iexists l
  iframe Hlog HB
  iexists js, R, C
  iframe %hwf Hm HR HC HP
  iapply HN
  iframe Kp Hh

end Operations

end CrashRegistry

end Lantana
