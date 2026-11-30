/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.CrashGroup.Step

/-! # A group of workers crashed together: the group and its membership

The group of the two workers as a crash registry `groupS`: the readings of its tags, its link
(each worker has returned, or a promise `done i` is registered) and its dead state (the state is
`false`); the membership invariant `memInv`, which keeps the outer half of the record of the
members with what ties it to the pool; and `promise_create_fresh`, the creation of a promise with
the freshness of the new one, which the library's `promise_create` does not give.
-/

@[expose] public noncomputable section

namespace LantanaTest.CrashGroup

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Ordinals Ordinal Lantana Lantana.Model Lantana.CrashRegistry
open scoped Lantana.TrSpec Lantana.TrProp
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)

/-! ## Namespaces -/

/-- The namespace of the test: the registry's below `registryN`, the membership invariant at
`membersN`. -/
def groupN : Namespace := nroot.@"crashGroup"
def registryN : Namespace := groupN.@"registry"
def membersN : Namespace := groupN.@"members"

theorem registryN_subset : (↑registryN : CoPset) ⊆ ⊤ \ ↑membersN := by
  intro p hp
  refine Iris.Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint groupN (by decide : "registry" ≠ "members") p ⟨hp, h'⟩

theorem membersN_subset : (↑membersN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

/-! ## The readings -/

/-- Thread `i` has returned, or the state is `false`. -/
def ReturnedOrDead (i : ThreadId) (σ : St) (tp : ThreadPool Exp) : Prop :=
  tp[i]? = some .ret ∨ σ = false

/-- Each worker has returned, or a promise `done i` is registered among `tags`. -/
def Linked (tags : OblMap Tag) (tp : ThreadPool Exp) : Prop :=
  ∀ i, (i = 1 ∨ i = 2) → tp[i]? = some .ret ∨ ∃ k, get? tags k = some (.done i)

section Readings
variable {GF : BundledGFunctors}

/-- The reading of the goal of a promise with tag `t`. -/
def goalReading (t : Tag) : TrSpec Exp St Empty GF := TrSpec.state (ReturnedOrDead t.thread)

/-- The reading of the link. -/
def linkReading (tags : OblMap Tag) : TrSpec Exp St Empty GF :=
  TrSpec.state fun _ tp => Linked tags tp

/-- The reading of the dead state. -/
def deadReading : TrSpec Exp St Empty GF := TrSpec.state fun σ _ => σ = false

/-- The reading of the group's registry, before any ghost state: `□ₛ spec groupS`. -/
def groupReading : TrSpec Exp St Empty GF :=
  □ₛ ((TrSpec.exists fun tags : OblMap Tag => linkReading tags ∧ₛ
     TrSpec.forall fun k : OblId => TrSpec.forall fun t : Tag =>
       ⌜get? tags k = some t⌝ₛ →ₛ (TrSpec.true Uₛ goalReading t)) ∨ₛ deadReading)

end Readings

/-! ## The link and the tie -/

section Link
variable {GF : BundledGFunctors} [GroupGS GF]

/-- The part of the link for worker `i`: it has returned, or a promise `done i` is registered. -/
def linkOf (i : ThreadId) (tags : OblMap Tag) : IProp GF :=
  iprop(retRec i ∨ ⌜∃ k, get? tags k = some (.done i)⌝)

instance linkOf_timeless (i : ThreadId) (tags : OblMap Tag) :
    Timeless (linkOf (GF := GF) i tags) := by
  unfold linkOf; infer_instance

/-- A fresh promise keeps the link. -/
theorem linkOf_insert {i : ThreadId} {tags : OblMap Tag} {k : OblId} (t : Tag)
    (hk : get? tags k = none) :
    linkOf (GF := GF) i tags ⊢ linkOf i (insert tags k t) := by
  unfold linkOf
  iintro (#Hr | %⟨k', hk'⟩)
  · ileft
    iexact Hr
  · iright
    ipureintro
    refine ⟨k', ?_⟩
    have hne : k ≠ k' := fun h => by rw [h, hk'] at hk; cases hk
    rw [get?_insert_ne hne]
    exact hk'

/-- A discharged promise that is not a `done i` keeps the link of `i`. -/
theorem linkOf_delete {i : ThreadId} {tags : OblMap Tag} {k : OblId}
    (hk : get? tags k ≠ some (.done i)) :
    linkOf (GF := GF) i tags ⊢ linkOf i (delete tags k) := by
  unfold linkOf
  iintro (#Hr | %⟨k', hk'⟩)
  · ileft
    iexact Hr
  · iright
    ipureintro
    refine ⟨k', ?_⟩
    have hne : k ≠ k' := fun h => hk (h ▸ hk')
    rw [get?_delete_ne hne]
    exact hk'

/-- The link of a thread that has returned. -/
theorem linkOf_ret (i : ThreadId) (tags : OblMap Tag) :
    retRec (GF := GF) i ⊢ linkOf i tags := by
  unfold linkOf
  iintro #Hr
  ileft
  iexact Hr

/-- The discharge of a promise `done i`, once thread `i` has returned, keeps the link. -/
theorem linkOf_delete_done {i j : ThreadId} {tags : OblMap Tag} {k : OblId}
    (hk : get? tags k = some (.done i)) :
    retRec (GF := GF) i ⊢ linkOf j tags -∗ linkOf j (delete tags k) := by
  iintro #Hr Hl
  by_cases hij : i = j
  · subst hij
    iapply linkOf_ret $$ Hr
  · iapply linkOf_delete ?_ $$ Hl
    rw [hk]
    exact fun h => hij (Tag.done.inj (Option.some.inj h))

/-- The discharge of a promise `mid i` keeps the link. -/
theorem linkOf_delete_mid {i j : ThreadId} {tags : OblMap Tag} {k : OblId}
    (hk : get? tags k = some (.mid i)) :
    linkOf (GF := GF) j tags ⊢ linkOf j (delete tags k) :=
  linkOf_delete (by rw [hk]; exact fun h => Tag.noConfusion (Option.some.inj h))

/-- Worker `i` is a member, or has returned. -/
def tieOf (i : ThreadId) (js : List ThreadId) : IProp GF := iprop(⌜i ∈ js⌝ ∨ retRec i)

instance tieOf_timeless (i : ThreadId) (js : List ThreadId) :
    Timeless (tieOf (GF := GF) i js) := by
  unfold tieOf; infer_instance

/-- With the state interpretation, the members are the workers that have not returned. -/
theorem tieOf_state {σ : St} {tp : ThreadPool Exp} {i : ThreadId} {js : List ThreadId} :
    groupInterp (GF := GF) σ tp ⊢ tieOf i js -∗ ⌜i ∈ js ∨ tp[i]? = some .ret⌝ := by
  unfold tieOf
  iintro Hs (%h | Hr)
  · ipureintro
    exact .inl h
  · ihave %h := retRec_state σ tp i $$ Hs Hr
    ipureintro
    exact .inr h

/-- A member that ends, once it has returned. -/
theorem tieOf_filter {i j : ThreadId} {js : List ThreadId} :
    retRec (GF := GF) j ⊢ tieOf i js -∗ tieOf i (js.filter (· ≠ j)) := by
  unfold tieOf
  iintro #Hr (%h | #Hr')
  · by_cases hij : i = j
    · subst hij
      iright
      iexact Hr
    · ileft
      ipureintro
      simpa [hij] using h
  · iright
    iexact Hr'

end Link

/-! ## The group -/

section Group
variable {GF : BundledGFunctors} [ModelGS Empty GF] [GroupGS GF]

/-- A record that thread `i` has returned guarantees the goal of its tags. -/
theorem guar_retRec (i : ThreadId) :
    ⊢@{IProp GF} retRec i ⊨ₜ TrSpec.state (ReturnedOrDead i) :=
  guar_state _ _ fun σ _ tp => by
    iintro ⟨Hs, Hr⟩
    ihave %h := retRec_state σ tp i $$ Hs Hr
    ipureintro
    exact .inl h

/-- The dead state guarantees the goal of every tag. -/
theorem guar_deadRec (i : ThreadId) :
    ⊢@{IProp GF} deadRec ⊨ₜ TrSpec.state (ReturnedOrDead i) :=
  guar_state _ _ fun σ _ tp => by
    iintro ⟨Hs, Hd⟩
    ihave %h := deadRec_state σ tp $$ Hs Hd
    ipureintro
    exact .inr h

/-- The group of the two workers. -/
def groupS : Spec Exp St Empty (GF := GF) Tag where
  N := registryN
  left _ := TrSpec.true
  goal := goalReading
  layer _ := 0
  link tags := iprop(linkOf 1 tags ∗ linkOf 2 tags)
  linkSpec := linkReading
  guar_link tags := guar_state _ _ fun σ _ tp => by
    unfold linkOf
    iintro ⟨Hs, H₁, H₂⟩
    ihave %h₁ : ⌜tp[1]? = some .ret ∨ ∃ k, get? tags k = some (.done 1)⌝ $$ [Hs H₁]
    · icases H₁ with (Hr | %h)
      · ihave %h := retRec_state σ tp 1 $$ Hs Hr
        ipureintro
        exact .inl h
      · ipureintro
        exact .inr h
    ihave %h₂ : ⌜tp[2]? = some .ret ∨ ∃ k, get? tags k = some (.done 2)⌝ $$ [Hs H₂]
    · icases H₂ with (Hr | %h)
      · ihave %h := retRec_state σ tp 2 $$ Hs Hr
        ipureintro
        exact .inl h
      · ipureintro
        exact .inr h
    ipureintro
    rintro i (rfl | rfl)
    · exact h₁
    · exact h₂
  dead := deadRec
  deadSpec := deadReading
  guar_dead := guar_state _ _ fun σ _ tp => by
    iintro ⟨Hs, Hd⟩
    iapply deadRec_state σ tp $$ Hs Hd

/-- The link of the group. -/
theorem link_groupS (tags : OblMap Tag) :
    (groupS (GF := GF)).link tags ⊣⊢ linkOf 1 tags ∗ linkOf 2 tags := .rfl

/-- The dead state of the group. -/
theorem dead_groupS : (groupS (GF := GF)).dead ⊣⊢ deadRec := .rfl

/-- The reading of the group's registry is `groupReading`. -/
theorem always_spec_groupS : (□ₛ spec (groupS (GF := GF))) = groupReading := rfl

/-- The goal of every tag is guaranteed by the dead state. -/
theorem guar_deadRec_goal (t : Tag) : ⊢@{IProp GF} deadRec ⊨ₜ (groupS (GF := GF)).goal t :=
  guar_deadRec t.thread

/-- The goal of the tags of thread `i` is guaranteed by its record of return. -/
theorem guar_retRec_goal {t : Tag} {i : ThreadId} (hi : t.thread = i) :
    ⊢@{IProp GF} retRec i ⊨ₜ (groupS (GF := GF)).goal t :=
  hi ▸ guar_retRec t.thread

/-- Every formula guarantees the left reading of every tag. -/
theorem guar_left (t : Tag) (P : IProp GF) : ⊢ P ⊨ₜ (groupS (GF := GF)).left t :=
  guar_true

/-! ## The membership -/

variable [CrashRegistryG GF Tag]

/-- The membership invariant: the outer half of the record of the members, every worker a member
or returned; or the dead state, once the group has crashed. -/
def memInv (γ : Names) : IProp GF :=
  iprop((∃ js, members γ js ∗ tieOf 1 js ∗ tieOf 2 js) ∨ deadRec)

instance memInv_timeless (γ : Names) : Timeless (memInv (GF := GF) γ) := by
  unfold memInv; infer_instance

omit [ModelGS Empty GF] in
/-- The membership invariant once the group has crashed. -/
theorem memInv_dead (γ : Names) : deadRec ⊢@{IProp GF} memInv γ := by
  unfold memInv
  iintro #HD
  iright
  iexact HD

end Group

/-! ## Creating a fresh promise

`promise_create` does not say that the new promise was not registered. A member that keeps a link
about the other registered promises needs it, to see that the new tag does not overwrite one of
them. -/

section Fresh

variable {Expr State Event Val : Type} {GF : BundledGFunctors} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State] {Tag : Type}
  [CrashRegistryG GF Tag] {S : Spec Expr State Event (GF := GF) Tag} {γ : Names}
  {tags : OblMap Tag} {E : CoPset} {p : Parent} {K : OblIds}

/-- A map of nodes has no entry at a node whose children predicate is at hand (the library's
private `get?_eq_none_of_nodes`). -/
theorem get?_eq_none_of_nodes {C : ParentMap OblIds} {p : Parent} {K : OblIds} :
    ([∗map] p ↦ K ∈ C, Par.kids p K ∗ nodeHandle p) ⊢@{IProp GF} Par.kids p K -∗
      ⌜get? C p = none⌝ := by
  iintro HN Kp
  cases h : get? C p with
  | none => ipureintro; rfl
  | some K' =>
    icases BigSepM.bigSepM_lookup (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p)) h $$ HN
      with ⟨Kp', -⟩
    iexfalso
    iapply Par.kids_excl p _ _ $$ Kp Kp'

/-- **Missing from the library**: `promise_create` with, after the creation, the freshness
`get? tags k = none` of the new promise. The proof is the library's, which knows it. -/
theorem promise_create_fresh (t : Tag) (P Q : IProp GF) :
    opened S γ tags ⊢ kids γ p K -∗ Par.kids p K ∗
      ∀ k, Par.kids p (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k (S.layer t) -∗ ▷ (P ⊨ₜ S.left t) -∗ ▷ (Q ⊨ₜ S.goal t) -∗ ▷ P -∗
        |={E}=>m ⌜get? tags k = none⌝ ∗ opened S γ (insert tags k t) ∗
          kids γ p (K.insert k) ∗ own γ k t p ∗ kids γ (.obl k) ∅ ∗ promisePers S k t P Q := by
  unfold opened core promisePers
  iintro ⟨%l, Hl, ⟨%js, %M, %C, %⟨hwf, htags⟩, Hm, HR, HC, HN, HA⟩, HB⟩ Hk
  subst htags
  unfold kids kidsAuth
  icases ghost_map_lookup $$ HC Hk with %hp
  icases (BigSepM.bigSepM_delete (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p)) hp).1 $$ HN
    with ⟨⟨Kp, Hh⟩, HN⟩
  iframe Kp
  iintro %k Kp Kk Oa #W #HG₁ #HG₂ HP
  by_cases hpk : p = .obl k
  · subst hpk
    iexfalso
    iapply Par.kids_excl _ _ _ $$ Kp Kk
  icases get?_eq_none_of_nodes $$ HN Kk with %hk
  rw [get?_delete_ne hpk] at hk
  have hMk : get? M k = none := by
    cases h : get? M k with
    | none => rfl
    | some x =>
      obtain ⟨K', hK'⟩ := (hwf.obl_iff k).2 ⟨x, h⟩
      rw [hK'] at hk
      cases hk
  have hk' : get? (insert C p (K.insert k)) (.obl k) = none := by
    rw [get?_insert_ne hpk]
    exact hk
  imod untilIGuar_init (N := S.oblN.@k) $$ Oa HG₁ HG₂ HP with U
  icases untilIGuar_split $$ U with ⟨Oa, #U⟩
  unfold own recordAuth logAuth
  imod ghost_map_insert k (t, p) hMk $$ HR with ⟨HR, Ho⟩
  imod ghost_map_update (K.insert k) $$ HC Hk with ⟨HC, Hk⟩
  imod ghost_map_insert (Parent.obl k) ∅ hk' $$ HC with ⟨HC, Hkk⟩
  imod MonoList.auth_own_update_app _ [(k, t)] $$ Hl with ⟨Hl, -⟩
  imodintro
  iframe Hk Ho Hkk
  isplitr
  · ipureintro
    rw [get?_tagsOf, hMk]
    rfl
  isplitl
  · iexists l ++ [(k, t)]
    iframe Hl
    isplitr [HB]
    · iexists js, insert M k (t, p), insert (insert C p (K.insert k)) (.obl k) ∅
      isplitr
      · ipureintro
        exact ⟨hwf.insert_promise hp hk, tagsOf_insert⟩
      iframe Hm HR HC
      isplitl [HN Kp Kk Hh]
      · iapply (BigSepM.bigSepM_insert hk').2
        isplitl [Kk]
        · iframe Kk
          iempintro
        iapply BigSepM.bigSepM_insert_delete.2
        iframe HN Kp Hh
      · iapply (BigSepM.bigSepM_insert hMk).2
        iframe Oa W HA
    · inext
      iapply BigSepL.bigSepL_snoc.2
      iframe HB
      iexists P, Q
      iexact U
  · iexact U

end Fresh

end LantanaTest.CrashGroup
