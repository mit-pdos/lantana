/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashGroup.Step
public import Lantana.Extensions.CrashRegistry.Basic

/-! # A group of workers crashed together: the group and its membership

The group of the two workers as a crash registry `groupS` at a level, built on its readings
`groupReadings`: those of its tags, of its link (each worker has returned, or a promise `done i`
is registered) and of its dead state (the state is `false`); and the membership invariant
`memInv`, which keeps the outer half of the record of the members with what ties it to the pool,
with its handle `memHandle`. See `docs/adequacy.md`, §6.1.

## Main statements
`ReturnedOrDead`, `Linked`, `groupReadings`, `linkOf`, `tieOf`, `guar_retRec`, `guar_deadRec`,
`guar_link`, `guar_dead`, `groupS`, `guar_deadRec_goal`, `guar_retRec_goal`, `memInv`, `memHandle`,
`memHandle_alloc` -/

@[expose] public noncomputable section

namespace Lantana.CrashGroup

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex NoStepIndex.Formula
open Lantana.Model Lantana.CrashRegistry
open Ordinals (Ordinal)
open scoped Lantana.TrProp

/-! ## Namespaces -/

/-- The namespace of the example. -/
abbrev groupN : Namespace := nroot.@"crashGroup"

/-- The namespace of the registry's invariants. -/
abbrev registryN : Namespace := groupN.@"registry"

/-- The namespace of the membership invariant. -/
abbrev membersN : Namespace := groupN.@"members"

/-- The registry is outside the membership invariant. -/
theorem registryN_subset : (↑registryN : NSet Name) ⊆ ⊤ \ ↑membersN := by solve_ndisj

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
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [FactsIn B]

/-- The part of the link for worker `i`: it has returned, or a promise `done i` is registered. -/
def linkOf (i : ThreadId) (tags : OblMap Tag) : iProp B GF :=
  iprop(retRec i ∨ ⌜∃ k, get? tags k = some (.done i)⌝)

/-- The part of the link for a worker lives in the base. -/
instance linkOf_hasRank (i : ThreadId) (tags : OblMap Tag) :
    HasRank (linkOf (B := B) (GF := GF) i tags) Rank.zero := by
  unfold linkOf; infer_instance

theorem linkOf_insert {i : ThreadId} {tags : OblMap Tag} {k : OblId} (t : Tag)
    (hk : get? tags k = none) :
    linkOf (B := B) (GF := GF) i tags ⊢ linkOf i (insert tags k t) := by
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

theorem linkOf_delete {i : ThreadId} {tags : OblMap Tag} {k : OblId}
    (hk : get? tags k ≠ some (.done i)) :
    linkOf (B := B) (GF := GF) i tags ⊢ linkOf i (delete tags k) := by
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

theorem linkOf_ret (i : ThreadId) (tags : OblMap Tag) :
    retRec (B := B) (GF := GF) i ⊢ linkOf i tags := by
  unfold linkOf
  iintro #Hr
  ileft
  iexact Hr

theorem linkOf_delete_done {i j : ThreadId} {tags : OblMap Tag} {k : OblId}
    (hk : get? tags k = some (.done i)) :
    retRec (B := B) (GF := GF) i ⊢ linkOf j tags -∗ linkOf j (delete tags k) := by
  iintro #Hr Hl
  by_cases hij : i = j
  · subst hij
    iapply linkOf_ret $$ Hr
  · iapply linkOf_delete ?_ $$ Hl
    rw [hk]
    exact fun h => hij (Tag.done.inj (Option.some.inj h))

theorem linkOf_delete_mid {i j : ThreadId} {tags : OblMap Tag} {k : OblId}
    (hk : get? tags k = some (.mid i)) :
    linkOf (B := B) (GF := GF) j tags ⊢ linkOf j (delete tags k) :=
  linkOf_delete (by rw [hk]; exact fun h => Tag.noConfusion (Option.some.inj h))

/-- Worker `i` is a member, or has returned. -/
def tieOf (i : ThreadId) (js : List ThreadId) : iProp B GF := iprop(⌜i ∈ js⌝ ∨ retRec i)

/-- The tie of a worker lives in the base. -/
instance tieOf_hasRank (i : ThreadId) (js : List ThreadId) :
    HasRank (tieOf (B := B) (GF := GF) i js) Rank.zero := by
  unfold tieOf; infer_instance

theorem tieOf_state {σ : St} {tp : ThreadPool Exp} {i : ThreadId} {js : List ThreadId} :
    groupInterp (B := B) (GF := GF) σ tp ⊢ tieOf i js -∗ ⌜i ∈ js ∨ tp[i]? = some .ret⌝ := by
  unfold tieOf
  iintro Hs (%h | Hr)
  · ipureintro
    exact .inl h
  · ihave %h := retRec_state σ tp i $$ Hs Hr
    ipureintro
    exact .inr h

theorem tieOf_filter {i j : ThreadId} {js : List ThreadId} :
    retRec (B := B) (GF := GF) j ⊢ tieOf i js -∗ tieOf i (js.filter (· ≠ j)) := by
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

/-! ## The guarantees of the facts -/

section Guarantees
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] [ModelIn Empty B] [TraceIn Exp St Empty B] [FactsIn B]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF} {s : Ordinal.{0}}

/-- That worker `i` has returned guarantees its reading. -/
theorem guar_retRec (i : ThreadId) :
    ⊢ guarAt β d s (retRec i) (TrProp.state (ReturnedOrDead i)) :=
  guarAt_state _ _ fun σ _ tp => by
    iintro ⟨Hs, Hr⟩
    ihave %h := retRec_state σ tp i $$ Hs Hr
    ipureintro
    exact .inl h

/-- That the state is `false` guarantees the reading of every worker. -/
theorem guar_deadRec (i : ThreadId) :
    ⊢ guarAt β d s deadRec (TrProp.state (ReturnedOrDead i)) :=
  guarAt_state _ _ fun σ _ tp => by
    iintro ⟨Hs, Hd⟩
    ihave %h := deadRec_state σ tp $$ Hs Hd
    ipureintro
    exact .inr h

/-- The link guarantees its reading. -/
theorem guar_link (tags : OblMap Tag) :
    ⊢ guarAt β d s iprop(linkOf 1 tags ∗ linkOf 2 tags) (linkReading tags) :=
  guarAt_state (fun _ tp => Linked tags tp) _ fun σ _ tp => by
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

/-- The dead state guarantees its reading. -/
theorem guar_dead : ⊢ guarAt β d s deadRec deadReading :=
  guarAt_state (fun σ _ => σ = false) _ fun σ _ tp => by
    iintro ⟨Hs, Hd⟩
    iapply deadRec_state σ tp $$ Hs Hd

end Guarantees

/-! ## The group -/

section Group
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [ModelIn Empty B] [TraceIn Exp St Empty B] [FactsIn B] {s : Ordinal.{0}} {G : L.Know}

variable (L s) in
/-- The group of the two workers, its promises at the level `s`: the link and the dead state
are the native codes of propositions of the base. -/
def groupS : Spec L Tag s where
  toReadings := groupReadings
  N := registryN
  layer _ := 0
  link tags := Code.ofProp iprop(linkOf 1 tags ∗ linkOf 2 tags)
  guar_link tags _ := guar_link tags
  dead := Code.ofProp deadRec
  guar_dead _ := guar_dead
  dead_persistent _ := factRec_persistent _

theorem groupS_link (tags : OblMap Tag) :
    ((groupS L s).link tags).pred G ⊣⊢ linkOf 1 tags ∗ linkOf 2 tags := .rfl

theorem groupS_dead : (groupS L s).dead.pred G ⊣⊢ deadRec := .rfl

/-- The dead state guarantees the goal of every promise of the group. -/
theorem guar_deadRec_goal (t : Tag) : ⊢ L.guarAt G s deadRec ((groupS L s).goal t) :=
  guar_deadRec t.thread

/-- That worker `i` has returned guarantees the goal of its promises. -/
theorem guar_retRec_goal {t : Tag} {i : ThreadId} (hi : t.thread = i) :
    ⊢ L.guarAt G s (retRec i) ((groupS L s).goal t) :=
  hi ▸ guar_retRec t.thread

/-- Everything guarantees the left reading of every promise of the group. -/
theorem guar_groupS_left (t : Tag) (P : iProp B GF) : ⊢ L.guarAt G s P ((groupS L s).left t) :=
  guarAt_true

end Group

/-! ## The membership -/

section Membership
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r} [FactsIn B]
  [Component (GenMap (GhostVarR (List Member))) B]

/-- The membership invariant: the outer half of the record of the members, every worker a member
or returned; or the dead state, once the group has crashed. -/
def memInv (γ : Names) : iProp B GF :=
  iprop((∃ js, members γ js ∗ tieOf 1 js ∗ tieOf 2 js) ∨ deadRec)

/-- The membership invariant lives in the base. -/
instance memInv_hasRank (γ : Names) : HasRank (memInv (B := B) (GF := GF) γ) Rank.zero := by
  unfold memInv; infer_instance

theorem memInv_dead (γ : Names) : deadRec ⊢@{iProp B GF} memInv γ := by
  unfold memInv
  iintro #HD
  iright
  iexact HD

variable (L) in
/-- The handle of the membership invariant, the native code of a proposition of the base, in the
namespace `membersN`. -/
abbrev memHandle [FragmentIn handles.{3} S] [Handles L] (γ : Names) : iProp B GF :=
  (Code.ofProp (L := L) (memInv γ)).handle ↑membersN

/-- Allocating the membership invariant from its content. -/
theorem memHandle_alloc [FragmentIn handles.{3} S] [Handles L] (G : L.Know) (E : NSet Name)
    (γ : Names) : memInv γ ⊢ L.fupdAt G E E (memHandle L γ) :=
  Code.handle_alloc (Code.ofProp (memInv γ)) G ↑membersN

end Membership

end Lantana.CrashGroup
