/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Algebra.BCred
public import Lantana.Lib
public import Lantana.Upstream.FUpd
public import Lantana.Prelude.NatMap
public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.Soundness
public import NoStepIndex.ProofMode.Invariants

/-! # The ghost libraries and the masked update at Lantana's universes

The libraries of `Lantana/Lib/` in a base that is their product, with components in `Type`, `Type 1`
(layers) and `Type 2` (fuel): instance search finds each component and gives every proposition the
least rank, so that an invariant stores it with no side condition; small examples of each library.
Then, at any base in `Type 2`: invariants opened with `iinv`, an invariant that stores an invariant,
big operators, pure facts read under updates, soundness, the laws of `Lantana/Upstream/FUpd.lean`,
and which names of laws resolve outside `namespace NoStepIndex`. -/

@[expose] public noncomputable section

namespace LantanaTest.Lib.Libraries
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex Lantana
open Ordinals (Ordinal)

/-- The base: the heap, the algebras of the libraries, and bounded credits of fuel. The ghost map
stores layers, in `Type 1`; the monotone list fuel, in `Type 2`. -/
abbrev Base : Type 2 :=
  HeapR Nat Nat NatMap × GenMap TokenR × GenMap (GhostVarR Bool) ×
    GenMap (GhostMapR Nat Layer NatMap) × GenMap MonoNat × GenMap (MonoList (DiscreteO Fuel)) ×
    GenMap LockLevelR × GenMap (BCred Fuel)

example : HeapIn Nat Nat NatMap Base := inferInstance
example : Component (GenMap TokenR) Base := inferInstance
example : Component (GenMap (GhostVarR Bool)) Base := inferInstance
example : GhostMapIn Nat Layer NatMap Base := inferInstance
example : Component (GenMap MonoNat) Base := inferInstance
example : Component (GenMap (MonoList (DiscreteO Fuel))) Base := inferInstance
example : Component (GenMap LockLevelR) Base := inferInstance
example : Component (GenMap (BCred Fuel)) Base := inferInstance

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  [NativeLabel U] {β : Bound Ordinal.{2}} [RankIn Rank.zero β] {N E : NSet Name}

section Libraries
variable {D : (r : Ordinal.{2}) → LabelAt Base GF U r → iProp Base GF} [ReadsNative D]

/-- The propositions of the libraries have the least rank, found by instance search. -/
example (γ₁ γ₂ γ₃ γ₄ γ₅ γ₆ γ₇ γ₈ : GName) (f : Fuel) (ℓ : Layer) :
    HasRank (iprop(token γ₁ ∗ (γ₂ ↪VAR true) ∗ (γ₃ ↪◯MAP[0] ℓ) ∗ (γ₄ ↪◯MN 2) ∗
      (γ₅ ↪◯ML [f]) ∗ (γ₆ ↪◯MZ 3) ∗ lockLevelLb γ₇ ℓ ∗ ownBaseNamed γ₈ (BCred.credit f) ∗
      pointsTo 0 (.own 1) 1) : iProp Base GF) Rank.zero :=
  inferInstance

/-! ## Tokens -/

theorem tokens_distinct : ⊢ (|==> ∃ t t', ⌜t ≠ t'⌝ ∗ token t ∗ token t' : iProp Base GF) := by
  imod token_alloc with ⟨%t, Ht⟩
  imod token_alloc_cofinite [t] with ⟨%t', %ht', Ht'⟩
  imodintro
  iexists t, t'
  iframe Ht Ht'
  ipureintro
  exact fun e => ht' (by simp [e])

/-- A token owned twice gives `False`. -/
example (γ : GName) : (token γ ∗ token γ : iProp Base GF) ⊢ False := by
  iintro ⟨H₁, H₂⟩
  iapply token_exclusive γ $$ [$H₁ $H₂]

/-! ## A flag set once, with the halves of a ghost variable -/

/-- The flag `γ` with the token `t`: unset, or set with the token given up. -/
abbrev flag (t γ : GName) : iProp Base GF :=
  iprop((γ ↪VAR{.own (1 : Qp).half} false) ∨ (token t ∗ γ ↪VAR{.own (1 : Qp).half} true))

theorem flag_alloc (N : NSet Name) [InfiniteNames N] :
    ⊢ fupd β (dec D) E E
      iprop(∃ t γ, invP N (flag t γ) ∗ token t ∗ γ ↪VAR{.own (1 : Qp).half} false) := by
  imod token_alloc with ⟨%t, Ht⟩
  imod ghostVar_alloc_halves false with ⟨%γ, Hγ, Hγ'⟩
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
  · imod ghostVar_update_halves_agree true $$ [$Hγ $Hγ'] with ⟨-, Hγ, Hγ'⟩
    imod Hclose $$ [Ht Hγ']
    · iright
      iframe Ht Hγ'
    imodintro
    iexact Hγ
  · icombine Ht Ht' gives %h
    exact h.elim

/-- Two halves of a variable make the whole, which no third fraction joins. -/
example (γ : GName) (a b : Bool) :
    (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} b) ∗ (γ ↪VAR{.discard} a) ⊢
      (False : iProp Base GF) := by
  iintro ⟨H1, H2, H3⟩
  icases ghostVar_combine_halves $$ [$H1 $H2] with ⟨H, -⟩
  iapply ghostVar_full_false $$ [$H3 $H]

/-- Two fractions of a variable agree. -/
example (γ : GName) (a b : Bool) (q₁ q₂ : Qp) :
    (γ ↪VAR{.own q₁} a) ∗ (γ ↪VAR{.own q₂} b) ⊢ (⌜a = b⌝ : iProp Base GF) := by
  iintro ⟨H₁, H₂⟩
  icases ghostVar_combine $$ [$H₁ $H₂] with ⟨-, %h⟩
  ipureintro
  exact h

/-- The two halves of a variable update together. -/
example (γ : GName) (a b : Bool) :
    (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} b) ⊢
      (iprop(|==> ((γ ↪VAR{.own (1 : Qp).half} true) ∗ (γ ↪VAR{.own (1 : Qp).half} true))) :
        iProp Base GF) := by
  iintro ⟨H₁, H₂⟩
  iapply ghostVar_update_2 true (Qp.half_add_half 1) $$ [$H₁ $H₂]

/-! ## A ghost map of layers -/

theorem ghostMap_lookup_update (γ : GName) (m : NatMap Layer) (k : Nat) (v w : Layer) :
    (γ ↪●MAP m) ∗ (γ ↪◯MAP[k] v) ⊢
      (iprop(|==> (⌜get? m k = some v⌝ ∗ (γ ↪●MAP insert m k w) ∗ γ ↪◯MAP[k] w)) :
        iProp Base GF) := by
  iintro ⟨Hm, Hk⟩
  icombine Hm Hk gives %hk
  imod ghostMap_update w $$ [$Hm $Hk] with ⟨Hm, Hk⟩
  imodintro
  iframe Hm Hk
  ipureintro
  exact hk

/-- An element splits into halves, which join again. -/
example (γ : GName) (k : Nat) (v : Layer) :
    (γ ↪◯MAP[k] v) ⊢ ((γ ↪◯MAP[k] v) : iProp Base GF) := by
  iintro H
  icases ghostMapElem_halves $$ H with ⟨H1, H2⟩
  icases ghostMapElem_combine_halves $$ [$H1 $H2] with ⟨H, -⟩
  iexact H

/-- Two fractions of the authority agree on the map. -/
example (γ : GName) (m₁ m₂ : NatMap Layer) (q₁ q₂ : Qp) :
    (γ ↪●MAP{.own q₁} m₁) ∗ (γ ↪●MAP{.own q₂} m₂) ⊢ (⌜m₁ = m₂⌝ : iProp Base GF) := by
  iintro ⟨H₁, H₂⟩
  iapply ghostMapAuth_agree $$ [$H₁ $H₂]

/-- Owned elements, given back to the authority, join it. -/
example (γ : GName) (m m₀ : NatMap Layer) :
    (γ ↪●MAP m) ∗ ([∗map] k ↦ v ∈ m₀, γ ↪◯MAP[k] v) ⊢
      (|==> ∃ m' : NatMap Layer, γ ↪●MAP m' : iProp Base GF) := by
  iintro H
  imod ghostMap_update_big m₀ m₀ rfl $$ H with ⟨H, -⟩
  imodintro
  iexists _
  iexact H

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
  · iframe Hγ Hlb
  imod monoNat_update (n' := n + 1) (Nat.le_succ n) $$ Hγ with ⟨Hγ, Hlb'⟩
  imod Hclose $$ [Hγ]
  · iexists n + 1
    iexact Hγ
  imodintro
  iapply monoNat_lb_le (Nat.succ_le_succ hmn.2) $$ Hlb'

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

/-- A points-to made persistent gives back a fraction of itself. -/
example (l v : Nat) :
    pointsTo l (.own 1) v ⊢ (|==> ∃ q, pointsTo l (.own q) v : iProp Base GF) := by
  iintro H
  imod pointsTo_persist $$ H with H
  iapply pointsTo_unpersist $$ H

/-! ## A monotone list of fuel -/

/-- A list grows by an element, which the index of the old length then reads. -/
theorem monoList_push (f g : Fuel) :
    ⊢ (|==> ∃ γ, (γ ↪●ML [f, g]) ∗ γ ↪◯ML[1] g : iProp Base GF) := by
  imod monoList_alloc [f] with ⟨%γ, Hauth, -⟩
  imod monoList_auth_update [f, g] ⟨[g], rfl⟩ $$ Hauth with ⟨Hauth, #Hlb⟩
  imodintro
  iexists γ
  iframe Hauth
  iapply monoList_idx_get 1 rfl $$ Hlb

example (γ : GName) (l : List Fuel) (i : Nat) (a b : Fuel) :
    (γ ↪●ML l) ∗ (γ ↪◯ML[i] a) ∗ (γ ↪◯ML[i] b) ⊢ (⌜l[i]? = some a ∧ a = b⌝ : iProp Base GF) := by
  iintro ⟨Hauth, #Ha, #Hb⟩
  ihave %hl := monoList_auth_idx_lookup $$ [$Hauth $Ha]
  ihave %hab := monoList_idx_agree (a₁ := a) (a₂ := b) $$ [$Ha $Hb]
  ipureintro
  exact ⟨hl, hab⟩

/-! ## A monotone integer -/

theorem monoZ_tick (n : Int) (h : 0 ≤ n) :
    ⊢ (|==> ∃ γ, (γ ↪●MZ (n + 1)) ∗ γ ↪◯MZ n : iProp Base GF) := by
  imod monoZ_alloc n h with ⟨%γ, Hauth, #Hlb⟩
  imod monoZ_update (n' := n + 1) (by omega) $$ Hauth with ⟨Hauth, -⟩
  imodintro
  iexists γ
  iframe Hauth Hlb

example (γ : GName) (n m : Int) :
    (γ ↪●MZ n) ∗ (γ ↪◯MZ m) ⊢ (⌜m ≤ n⌝ : iProp Base GF) := by
  iintro ⟨Hauth, Hlb⟩
  icases monoZ_auth_lb_valid $$ [$Hauth $Hlb] with %⟨-, h⟩
  ipureintro
  exact h

/-- The authority gives its lower bound, which weakens to a smaller non-negative bound. -/
example (γ : GName) (n : Int) (h : 1 ≤ n) : (γ ↪●MZ n) ⊢ (γ ↪◯MZ 1 : iProp Base GF) := by
  iintro H
  ihave Hlb := monoZ_lb_get $$ H
  iapply monoZ_lb_le h (by omega) $$ Hlb

/-! ## A lock level -/

/-- A level rises, and a lower bound taken before stays below it. -/
theorem lockLevel_rise (ℓ ℓ' : Layer) (h : ℓ ≤ ℓ') :
    ⊢ (|==> ∃ γ, lockLevel γ (.own 1) ℓ' ∗ ⌜ℓ ≤ ℓ'⌝ : iProp Base GF) := by
  imod lockLevel_alloc ℓ with ⟨%γ, H⟩
  icases lockLevel_get_lockLevelLb $$ H with ⟨H, #Hlb⟩
  imod lockLevel_update h $$ H with H
  imodintro
  iexists γ
  iapply lockLevel_lockLevelLb_valid
  iframe H Hlb

/-! ## Ranks of invariants -/

/-- A body of ghost state has the least rank, so its invariant has the next one. -/
example (γ : GName) : HasRank (invP N (token γ : iProp Base GF)) (Rank.succ Rank.zero) :=
  inferInstance

/-- A connective defined by `def`. -/
def tokenDef (γ : GName) : iProp Base GF := token γ

/-- Instance search does not unfold a `def`: its rank is an instance stated after it. -/
example : True := by
  fail_if_success have : ∀ γ, ∃ r, HasRank (tokenDef (GF := GF) γ) r :=
    fun _ => ⟨_, inferInstance⟩
  trivial

instance HasRank.tokenDef (γ : GName) : HasRank (tokenDef γ : iProp Base GF) Rank.zero := by
  unfold LantanaTest.Lib.Libraries.tokenDef; infer_instance

example (γ : GName) [InfiniteNames N] : tokenDef γ ⊢ fupd β (dec D) E E (invP N (tokenDef γ)) :=
  invP_alloc N

end Libraries

/-! ## Invariants opened with `iinv`, at any base in `Type 2`

At the product `Base` of eight algebras, instance search for `iinv` exceeds the default
`synthInstance.maxSize`; the rules of the invariants do not depend on the base. -/

section General
variable {B : Type 2} [UCMRA B] {D : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF}
  [ReadsNative D]

/-- `iinv` opens an invariant of a namespace and gives its closing update. -/
example (Ns : Namespace) (P Q : iProp B GF) {r : Ordinal.{2}} [HasRank P r] [RankIn r β] :
    invP ↑Ns P ∗ (P -∗ P ∗ Q) ⊢ fupd β (dec D) ⊤ ⊤ Q := by
  iintro ⟨#Hinv, Huse⟩
  iinv Hinv with HP Hclose
  icases Huse $$ HP with ⟨HP, HQ⟩
  imod Hclose $$ HP
  imodintro
  iexact HQ

/-- An invariant that stores an invariant has the rank after the inner one. -/
example (P : iProp B GF) [HasRank P 2] : HasRank (invP N (invP N P)) (Rank.succ 3) :=
  inferInstance

/-- Both invariants are allocated and opened with `iinv`, one inside the other. -/
example (Ns : Namespace) (P Q : iProp B GF) [HasRank P 2] [RankIn 2 β] [RankIn 3 β] :
    P ∗ (P -∗ P ∗ Q) ⊢ fupd β (dec D) ⊤ ⊤ Q := by
  iintro ⟨HP, Huse⟩
  imod invP_alloc (↑(Ns.@1)) $$ HP with #Hinner
  imod invP_alloc (P := invP (↑(Ns.@1)) P) (↑(Ns.@2)) $$ Hinner with #Houter
  iinv Houter with #Hinner' Hclose
  iinv Hinner' with HP Hclose'
  icases Huse $$ HP with ⟨HP, HQ⟩
  imod Hclose' $$ HP
  imod Hclose $$ Hinner'
  imodintro
  iexact HQ

/-! ## Big operators -/

/-- One invariant per element of a list, allocated under one update. -/
example (Ns : Namespace) (Φ : Nat → iProp B GF) {r : Ordinal.{2}} [∀ n, HasRank (Φ n) r]
    [RankIn r β] (l : List Nat) :
    ([∗list] n ∈ l, Φ n) ⊢ fupd β (dec D) ⊤ ⊤ iprop([∗list] n ∈ l, invP (↑(Ns.@n)) (Φ n)) := by
  iintro H
  iapply bigSepL_fupd
  iapply BigSepL.bigSepL_impl $$ H
  imodintro
  iintro %k %n %- HΦ
  iapply invP_alloc (↑(Ns.@n)) $$ HΦ

/-! ## Pure facts under updates

With no later, a pure fact proved under an update holds: it is read off a hypothetical run while
the resources it used are kept. -/

example {φ : Prop} : (|==> ⌜φ⌝) ⊢ (⌜φ⌝ : iProp B GF) := Pred.bupd_pure φ

/-- `fupd_pure_keep`: the fact goes to the Lean context and `R` is kept. -/
example (R Q : iProp B GF) {φ : Prop} (hR : R ⊢ fupd β (dec D) ⊤ ⊤ iprop(⌜φ⌝))
    (hQ : φ → ⊢ Q) : R ⊢ fupd β (dec D) ⊤ ⊤ iprop(R ∗ Q) := by
  iintro HR
  imod fupd_pure_keep (R := R) $$ [HR] with ⟨%hφ, HR⟩
  · iframe HR
    iintro HR
    iapply hR $$ HR
  imodintro
  iframe HR
  iapply hQ hφ

/-- A family of hypothetical runs gives the conjunction of their facts. -/
example (R : iProp B GF) {φ : Nat → Prop} (hR : ∀ n, R ⊢ fupd β (dec D) ⊤ ⊤ iprop(⌜φ n⌝)) :
    R ⊢ fupd β (dec D) ⊤ ⊤ iprop(⌜∀ n, φ n⌝ ∗ R) := by
  iintro HR
  iapply fupd_pure_forall_keep
  iframe HR
  iintro %n HR
  iapply hR n $$ HR

example {φ : Nat → Prop} (h : ∀ n, ⊢ fupd β (dec D) ⊤ ⊤ (iprop(⌜φ n⌝) : iProp B GF)) :
    ⊢ fupd β (dec D) ⊤ ⊤ (iprop(⌜∀ n, φ n⌝) : iProp B GF) := by
  iapply fupd_pure_forall
  iintro %n
  iapply h n

/-- Soundness: a pure fact stored in an invariant, read under the update. -/
example (φ : Prop) (hφ : φ) : φ := by
  refine fupd_soundness (β := β) (d := dec D) UCMRA.unit_valid
    (?_ : ownBase (UCMRA.unit : B) ⊢ (_ : iProp B GF))
  iintro -
  imod invP_alloc (D := D) (P := iprop(⌜φ⌝)) (⊤ : NSet Name) $$ [] with #Hinv
  · ipureintro
    exact hφ
  imod invP_acc (NSet.subset_univ _) $$ Hinv with ⟨%h, Hclose⟩
  imod Hclose $$ []
  · ipureintro
    exact h
  imodintro
  ipureintro
  exact h

/-! ## The laws of `Lantana/Upstream/FUpd.lean`

Outside `namespace NoStepIndex`, `iapply` and `imod` find `fupd_mask_intro` ambiguous with
Iris-Lean's; the qualified name resolves it (see the last section). -/

section Laws

variable {E₁ E₂ Ef : NSet Name} {P Q : iProp B GF}

/-- `imod` on `fupd_mask_intro`: the update to the smaller mask, run with its premise. -/
example (h : E₂ ⊆ E₁) : P ⊢ fupd β (dec D) E₁ E₂ P := by
  iintro HP
  imod NoStepIndex.fupd_mask_intro h $$ [HP] with HP
  · iintro -
    iexact HP
  imodintro
  iexact HP

/-- `iapply` on `fupd_mask_intro`: the closing update in the context, run at the end. -/
example (h : E₂ ⊆ E₁) : P ⊢ fupd β (dec D) E₁ E₂ (fupd β (dec D) E₂ E₁ P) := by
  iintro HP
  iapply NoStepIndex.fupd_mask_intro h
  iintro Hclose
  imod Hclose
  imodintro
  iexact HP

example (h : E₁ ## Ef) : fupd β (dec D) E₁ E₂ P ⊢ fupd β (dec D) (E₁ ∪ Ef) (E₂ ∪ Ef) P :=
  fupd_mask_frame_right h

example : fupd β (dec D) E₁ E₂ P ∗ (P -∗ Q) ⊢ fupd β (dec D) E₁ E₂ Q := fupd_wand_right

/-- `imod` at a starting mask that is not the goal's fails, with advice. -/
example (h : E₂ ⊆ E₁) : fupd β (dec D) E₂ E₂ P ⊢ fupd β (dec D) E₁ E₁ P := by
  iintro H
  fail_if_success imod H
  imod fupd_mask_subset h with Hclose
  imod H
  imod Hclose
  imodintro
  iexact H

/-- `imodintro` on a mask-changing update fails, with advice. -/
example (h : E₂ ⊆ E₁) : P ⊢ fupd β (dec D) E₁ E₂ P := by
  iintro HP
  fail_if_success imodintro
  iapply NoStepIndex.fupd_mask_intro h
  iintro -
  iexact HP

/-- A wand under an update, applied to an argument under the same update, or outside it. -/
example : fupd β (dec D) E E iprop(P -∗ Q) ∗ fupd β (dec D) E E P ⊢ fupd β (dec D) E E Q := by
  iintro ⟨H, HP⟩
  ispecialize H $$ HP
  iexact H

example : fupd β (dec D) E₁ E₂ iprop(P -∗ Q) ∗ P ⊢ fupd β (dec D) E₁ E₂ Q := by
  iintro ⟨H, HP⟩
  ispecialize H $$ HP
  iexact H

/-- A conjunction and a universal quantifier under an update. -/
example : fupd β (dec D) E₁ E₂ iprop(P ∧ Q) ⊢ fupd β (dec D) E₁ E₂ Q := by
  iintro H
  icases H with ⟨-, H⟩
  iexact H

example (Φ : Nat → iProp B GF) :
    fupd β (dec D) E₁ E₂ iprop(∀ n, Φ n) ⊢ fupd β (dec D) E₁ E₂ (Φ 0) := by
  iintro H
  ispecialize H $$ %0
  iexact H

end Laws

/-! ## Names of the laws outside `namespace NoStepIndex`

A law of the update has two candidates, the package's and Iris-Lean's (over `BIFUpdate`, with no
instance here): a term with its expected type resolves to the package's; `iapply` and `imod` find
some names ambiguous, and the qualified name resolves them. -/

section Resolution

variable {E₁ E₂ : NSet Name} {P Q : iProp B GF}

example (h : P ⊢ Q) : fupd β (dec D) E₁ E₂ P ⊢ fupd β (dec D) E₁ E₂ Q := fupd_mono h

example : P ⊢ fupd β (dec D) E E P := fupd_intro

example : fupd β (dec D) E₁ E₂ P ∗ Q ⊢ fupd β (dec D) E₁ E₂ iprop(P ∗ Q) := fupd_frame_right

example (h : E₂ ⊆ E₁) : P ⊢ fupd β (dec D) E₁ E₂ P := by
  iintro HP
  fail_if_success iapply fupd_mask_intro h
  iapply NoStepIndex.fupd_mask_intro h
  iintro -
  iexact HP

end Resolution

end General

end LantanaTest.Lib.Libraries

/-! ## Inside the namespace `Lantana`

There the names that the package shares with Iris-Lean are the package's (the export of
`Lantana/IProp.lean`), under `iapply` and `imod` too. -/

namespace Lantana.LibrariesTest
open Iris Iris.BI Iris.ProofMode NoStepIndex
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} B GF U → iProp B GF} {E₁ E₂ : NSet Name} {P Q : iProp B GF}

example (h : E₂ ⊆ E₁) : P ⊢ fupd β d E₁ E₂ P := by
  iintro HP
  iapply fupd_mask_intro h
  iintro -
  iexact HP

example (h : P ⊢ Q) : fupd β d E₁ E₂ P ⊢ fupd β d E₁ E₂ Q := by
  iintro H
  iapply fupd_mono h
  iexact H

end Lantana.LibrariesTest

end
