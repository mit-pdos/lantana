/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.CrashGroup.Step

/-! # A group of workers crashed together: the group and its membership

The group of the two workers as a crash registry `groupS`, built on its readings
`groupReadings`: those of its tags, of its link (each worker has returned, or a promise `done i`
is registered) and of its dead state (the state is `false`); and the membership invariant
`memInv`, which keeps the outer half of the record of the members with what ties it to the pool.
See `docs/adequacy.md`, §6.1.
-/

@[expose] public noncomputable section

namespace LantanaTest.CrashGroup

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Lantana Lantana.Model Lantana.CrashRegistry
open scoped Lantana.TrProp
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

/-- The reading of the goal of a promise with tag `t`. -/
def goalReading (t : Tag) : TrProp (EventCfg Exp St Empty) :=
  TrProp.state (ReturnedOrDead t.thread)

/-- The reading of the link. -/
def linkReading (tags : OblMap Tag) : TrProp (EventCfg Exp St Empty) :=
  TrProp.state fun _ tp => Linked tags tp

/-- The reading of the dead state. -/
def deadReading : TrProp (EventCfg Exp St Empty) := TrProp.state fun σ _ => σ = false

/-- The readings of the group: the left sides `True`, the goals `goalReading`, the link's
`linkReading` and the dead state's `deadReading`. -/
def groupReadings : Readings Exp St Empty Tag where
  left _ := ⌜True⌝ₜ
  goal := goalReading
  linkSpec := linkReading
  deadSpec := deadReading

end Readings

/-! ## The link and the tie -/

section Link
variable {GF : WorldSig} [GroupGS GF]

/-- The part of the link for worker `i`: it has returned, or a promise `done i` is registered. -/
def linkOf (i : ThreadId) (tags : OblMap Tag) : IProp GF :=
  iprop(retRec i ∨ ⌜∃ k, get? tags k = some (.done i)⌝)

instance linkOf_hasRank (i : ThreadId) (tags : OblMap Tag) :
    HasRank (linkOf (GF := GF) i tags) Rank.zero := by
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

instance tieOf_hasRank (i : ThreadId) (js : List ThreadId) :
    HasRank (tieOf (GF := GF) i js) Rank.zero := by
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
variable {GF : WorldSig} [InvGS GF] [ModelGS Empty GF.G] [GroupGS GF]

/-- A record that thread `i` has returned guarantees the goal of its tags. -/
theorem guar_retRec (i : ThreadId) :
    ⊢@{IProp GF} retRec i ⊨ₜ TrProp.state (ReturnedOrDead i) :=
  guar_state _ _ fun σ _ tp => by
    iintro ⟨Hs, Hr⟩
    ihave %h := retRec_state σ tp i $$ Hs Hr
    ipureintro
    exact .inl h

/-- The dead state guarantees the goal of every tag. -/
theorem guar_deadRec (i : ThreadId) :
    ⊢@{IProp GF} deadRec ⊨ₜ TrProp.state (ReturnedOrDead i) :=
  guar_state _ _ fun σ _ tp => by
    iintro ⟨Hs, Hd⟩
    ihave %h := deadRec_state σ tp $$ Hs Hd
    ipureintro
    exact .inr h

/-- The group of the two workers. -/
def groupS : Spec Exp St Empty (IProp GF) Tag Rank.zero where
  toReadings := groupReadings
  N := registryN
  layer _ := 0
  labels c := c.1 ≤ Rank.zero
  link tags := iprop(linkOf 1 tags ∗ linkOf 2 tags)
  guar_link tags := guar_state (fun _ tp => Linked tags tp) _ fun σ _ tp => by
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
  guar_dead := guar_state (fun σ _ => σ = false) _ fun σ _ tp => by
    iintro ⟨Hs, Hd⟩
    iapply deadRec_state σ tp $$ Hs Hd

instance groupS_ranked : (groupS (GF := GF)).Ranked where
  labels_iff _ := .rfl
  link_hasRank _ := by unfold groupS; infer_instance
  dead_hasRank := by unfold groupS; infer_instance

/-- The link of the group. -/
theorem groupS_link (tags : OblMap Tag) :
    (groupS (GF := GF)).link tags ⊣⊢ linkOf 1 tags ∗ linkOf 2 tags := .rfl

/-- The dead state of the group. -/
theorem groupS_dead : (groupS (GF := GF)).dead ⊣⊢ deadRec := .rfl

/-- The goal of every tag is guaranteed by the dead state. -/
theorem guar_deadRec_goal (t : Tag) : ⊢@{IProp GF} deadRec ⊨ₜ (groupS (GF := GF)).goal t :=
  guar_deadRec t.thread

/-- The goal of the tags of thread `i` is guaranteed by its record of return. -/
theorem guar_retRec_goal {t : Tag} {i : ThreadId} (hi : t.thread = i) :
    ⊢@{IProp GF} retRec i ⊨ₜ (groupS (GF := GF)).goal t :=
  hi ▸ guar_retRec t.thread

/-- Every formula guarantees the left reading of every tag. -/
theorem guar_groupS_left (t : Tag) (P : IProp GF) {r : GF.I} [HasRank P r] :
    ⊢ P ⊨ₜ (groupS (GF := GF)).left t :=
  guar_true

/-! ## The membership -/

variable [CrashRegistryG GF.G Tag]

/-- The membership invariant: the outer half of the record of the members, every worker a member
or returned; or the dead state, once the group has crashed. -/
def memInv (γ : Names) : IProp GF :=
  iprop((∃ js, members γ js ∗ tieOf 1 js ∗ tieOf 2 js) ∨ deadRec)

instance memInv_hasRank (γ : Names) : HasRank (memInv (GF := GF) γ) Rank.zero := by
  unfold memInv; infer_instance

omit [InvGS GF] [ModelGS Empty GF.G] in
/-- The membership invariant once the group has crashed. -/
theorem memInv_dead (γ : Names) : deadRec ⊢@{IProp GF} memInv γ := by
  unfold memInv
  iintro #HD
  iright
  iexact HD

end Group

end LantanaTest.CrashGroup
