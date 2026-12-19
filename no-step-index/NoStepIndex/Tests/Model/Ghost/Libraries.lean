module

public import Iris.Std.HeapInstances
public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Lib.Heap.Heap
public import NoStepIndex.Lib.Token
public import NoStepIndex.Lib.GhostVar
public import NoStepIndex.Lib.GhostMap
public import NoStepIndex.Lib.MonoNat

/-! # The ghost-state libraries

The first-order ghost state of `Lib/` (the heap, tokens, ghost variables, ghost maps, monotone
numbers) in a base that is their product: instance search finds each component and gives every
proposition the least rank, so that an invariant stores it with no side condition. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Model.Ghost.Libraries
open Iris Iris.BI Iris.ProofMode Iris.Std
open Ordinals (Ordinal)

/-- The finite maps from natural numbers. -/
abbrev NatMap : Type → Type := (_root_.Std.ExtTreeMap Nat · compare)

/-- The base: the product of the heap and of the four algebras of the libraries. -/
abbrev Base : Type :=
  HeapR Nat Nat NatMap × GenMap TokenR × GenMap (GhostVarR Bool) ×
    GenMap (GhostMapR Nat Nat NatMap) × GenMap MonoNat

example : HeapIn Nat Nat NatMap Base := inferInstance
example : Component (GenMap TokenR) Base := inferInstance
example : Component (GenMap (GhostVarR Bool)) Base := inferInstance
example : GhostMapIn Nat Nat NatMap Base := inferInstance
example : Component (GenMap MonoNat) Base := inferInstance

variable {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] {U : Type 1 → Type 1} [InvIn GF U]
  [NativeLabel U] {D : (r : Ordinal.{0}) → LabelAt Base GF U r → iProp Base GF} [ReadsNative D]
  {β : Bound Ordinal.{0}} [RankIn Rank.zero β] {N E : NSet Name}

/-- The propositions of the four libraries have the least rank, found by instance search. -/
example (γ₁ γ₂ γ₃ γ₄ : GName) :
    HasRank (iprop(token γ₁ ∗ (γ₂ ↪VAR true) ∗ (γ₃ ↪◯MAP[0] (1 : Nat)) ∗ (γ₄ ↪◯MN 2)) :
      iProp Base GF) Rank.zero :=
  inferInstance

/-! ## A flag set once -/

/-- The flag `γ` with the token `t`: unset, or set with the token given up. The invariant holds
half of the variable. -/
abbrev flag (t γ : GName) : iProp Base GF :=
  iprop((γ ↪VAR{.own (1 : Qp).half} false) ∨ (token t ∗ γ ↪VAR{.own (1 : Qp).half} true))

theorem flag_alloc (N : NSet Name) [InfiniteNames N] :
    ⊢ fupd β (dec D) E E
      iprop(∃ t γ, invP N (flag t γ) ∗ token t ∗ γ ↪VAR{.own (1 : Qp).half} false) := by
  imod token_alloc with ⟨%t, Ht⟩
  imod ghostVar_alloc false with ⟨%γ, Hγ⟩
  icases Hγ with ⟨Hγ, Hγ'⟩
  imod invP_alloc (P := flag t γ) N $$ [Hγ'] with #Hinv
  · ileft
    iexact Hγ'
  imodintro
  iexists t, γ
  iframe Hinv Ht Hγ

theorem flag_set (hNE : N ⊆ E) (t γ : GName) :
    invP N (flag t γ) ∗ token t ∗ (γ ↪VAR{.own (1 : Qp).half} false) ⊢
      fupd β (dec D) E E (γ ↪VAR{.own (1 : Qp).half} true) := by
  iintro ⟨#Hinv, Ht, Hγ⟩
  imod invP_acc hNE $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hγ' | ⟨Ht', _⟩)
  · icombine Hγ Hγ' as Hγ
    imod ghostVar_update true $$ Hγ with Hγ
    icases Hγ with ⟨Hγ, Hγ'⟩
    imod Hclose $$ [Ht Hγ']
    · iright
      iframe Ht Hγ'
    imodintro
    iexact Hγ
  · icombine Ht Ht' gives %h
    exact h.elim

theorem tokens_distinct : ⊢ (|==> ∃ t t', ⌜t ≠ t'⌝ ∗ token t ∗ token t' : iProp Base GF) := by
  imod token_alloc with ⟨%t, Ht⟩
  imod token_alloc_cofinite [t] with ⟨%t', %ht', Ht'⟩
  imodintro
  iexists t, t'
  iframe Ht Ht'
  ipureintro
  exact fun e => ht' (by simp [e])

/-! ## A monotone counter -/

/-- The counter `γ`: the whole authority over a monotone natural number. -/
abbrev counter (γ : GName) : iProp Base GF := iprop(∃ n, γ ↪●MN n)

theorem counter_alloc (N : NSet Name) [InfiniteNames N] :
    ⊢ fupd β (dec D) E E iprop(∃ γ, invP N (counter γ) ∗ γ ↪◯MN 0) := by
  imod monoNat_alloc 0 with ⟨%γ, Hγ, Hlb⟩
  imod invP_alloc (P := counter γ) N $$ [Hγ] with #Hinv
  · iexists 0
    iexact Hγ
  imodintro
  iexists γ
  iframe Hinv Hlb

theorem counter_tick (hNE : N ⊆ E) (γ : GName) (m : Nat) :
    invP N (counter γ) ∗ (γ ↪◯MN m) ⊢ fupd β (dec D) E E (γ ↪◯MN (m + 1)) := by
  iintro ⟨#Hinv, Hlb⟩
  imod invP_acc hNE $$ Hinv with ⟨⟨%n, Hγ⟩, Hclose⟩
  ihave %hmn := monoNat_auth_lb_valid $$ [Hγ Hlb]
  · isplitl [Hγ]
    · iexact Hγ
    · iexact Hlb
  imod monoNat_update (n' := n + 1) (Nat.le_succ n) $$ Hγ with ⟨Hγ, Hlb'⟩
  imod Hclose $$ [Hγ]
  · iexists n + 1
    iexact Hγ
  imodintro
  iapply monoNat_lb_le (Nat.succ_le_succ hmn.2) $$ Hlb'

/-! ## A ghost map -/

theorem ghostMap_lookup_update (γ : GName) (m : NatMap Nat) (k v w : Nat) :
    (γ ↪●MAP m) ∗ (γ ↪◯MAP[k] v) ⊢
      (iprop(|==> (⌜get? m k = some v⌝ ∗ (γ ↪●MAP insert m k w) ∗ γ ↪◯MAP[k] w)) :
        iProp Base GF) := by
  iintro ⟨Hm, Hk⟩
  icombine Hm Hk gives %hk
  imod ghostMap_update w $$ [Hm Hk] with ⟨Hm, Hk⟩
  · isplitl [Hm]
    · iexact Hm
    · iexact Hk
  imodintro
  isplitr
  · ipureintro
    exact hk
  · iframe Hm Hk

/-- The elements of `m` delete their keys together; the difference is Iris-Lean's
(`PartialMap.difference`), not the one of the tree maps. -/
theorem ghostMap_alloc_delete_big (m : NatMap Nat) :
    ⊢ (|==> ∃ γ, γ ↪●MAP (PartialMap.difference m m) : iProp Base GF) := by
  imod ghostMap_alloc m with ⟨%γ, Hm, Hel⟩
  imod ghostMap_delete_big m $$ [Hm Hel] with Hm
  · isplitl [Hm]
    · iexact Hm
    · iexact Hel
  imodintro
  iexists γ
  iexact Hm

/-! ## The heap -/

theorem pointsTo_halves (l v v' : Nat) :
    pointsTo l (.own (1 : Qp).half) v ∗ pointsTo l (.own (1 : Qp).half) v' ⊢
      (iprop(⌜v = v'⌝ ∗ pointsTo l (.own 1) v) : iProp Base GF) := by
  iintro ⟨H₁, H₂⟩
  icombine H₁ H₂ gives %h
  obtain ⟨-, rfl⟩ := h
  icombine H₁ H₂ as H
  iframe H
  ipureintro
  rfl

end Tests.Model.Ghost.Libraries
end NoStepIndex

end
