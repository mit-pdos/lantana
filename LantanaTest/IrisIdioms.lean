/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Cameras

/-! Tests for the idioms of proofs written against Iris-Lean, over Lantana's fancy update at the
closed world of `LantanaTest.Cameras`, with the namespaces of such a proof opened and the names
unqualified: invariants whose body's rank is found by instance search or needs a hint, an
invariant that stores an invariant, big operators, pure facts read under updates, cancelable
invariants, and which law names resolve outside `namespace Lantana`. -/

namespace LantanaTest.IrisIdioms

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana

/-- The closed world. -/
noncomputable abbrev TestGF : WorldSig := Cameras.modelSig Empty Empty Empty Empty

noncomputable local instance : InvDomain TestGF := InvDomain.full

section Invariants

variable {N : Namespace}

/-- `inv_alloc` and `inv_acc`, at the rank found for the body. -/
example (P : IProp TestGF) {r : TestGF.I} [HasRank P r] (h : ↑N ⊆ (⊤ : CoPset)) :
    P ={⊤}=∗ True := by
  iintro HP
  imod inv_alloc N ⊤ P $$ HP with #Hinv
  imod inv_acc h $$ Hinv with ⟨HP, Hclose⟩
  iapply Hclose $$ HP

/-- A body of ghost state has the least rank, so its invariant has the next one; both are
found by instance search. -/
example (γ : GName) (f : Fuel) :
    HasRank (inv N (iOwn γ (toAgree (⟨f⟩ : DiscreteO Fuel))) : IProp TestGF)
      (Rank.succ Rank.zero) :=
  inferInstance

/-- Allocate the ghost state and an invariant over it, with no rank written; open it with `iinv`
and read the agreement. -/
example (f g : Fuel) :
    ⊢@{IProp TestGF} |={⊤}=> ∃ γ, inv N (iOwn γ (toAgree (⟨f⟩ : DiscreteO Fuel))) ∗
      (iOwn γ (toAgree (⟨g⟩ : DiscreteO Fuel)) ={⊤}=∗ ⌜f = g⌝) := by
  imod iOwn_alloc (toAgree (⟨f⟩ : DiscreteO Fuel)) Agree.toAgree_valid with ⟨%γ, H⟩
  imod inv_alloc N ⊤ _ $$ H with #Hinv
  imodintro
  iexists γ
  isplitr
  · iexact Hinv
  iintro Hg
  iinv Hinv with Hf Hclose
  icombine Hf Hg gives %h
  imod Hclose $$ Hf
  imodintro
  ipureintro
  exact congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp h)

/-- A connective defined by `def`. -/
noncomputable def agreeFuel (γ : GName) (f : Fuel) : IProp TestGF :=
  iOwn γ (toAgree (⟨f⟩ : DiscreteO Fuel))

/-- Instance search does not unfold a `def`, so the body has no rank until an instance is stated
after the definition. -/
example : True := by
  fail_if_success have : ∀ γ f, ∃ r, HasRank (agreeFuel γ f) r := fun _ _ => ⟨_, inferInstance⟩
  trivial

instance agreeFuel_hasRank (γ : GName) (f : Fuel) : HasRank (agreeFuel γ f) Rank.zero := by
  unfold agreeFuel; infer_instance

example (γ : GName) (f : Fuel) : agreeFuel γ f ={⊤}=∗ inv N (agreeFuel γ f) := by
  iintro H
  iapply inv_alloc N ⊤ _ $$ H

/-- A body that quantifies over all propositions has no rank; quantifying over the propositions
that fit at a rank given by hand (`IPropAt TestGF r`, the subtype `{P // Fits r P}`) gives it that
rank. Under `inv`, a numeral rank in the subtype is elaborated before its type is known and the
rank of the body is not found; `IPropAt` names the world first. -/
example : True := by
  fail_if_success have : ∃ r, HasRank (iprop(∃ P : IProp TestGF, P)) r := ⟨_, inferInstance⟩
  fail_if_success have := fun N => inv N iprop(∃ P : {P : IProp TestGF // Fits 2 P}, P.1)
  trivial

example (Q : IProp TestGF) [HasRank Q 2] :
    Q ={⊤}=∗ inv N iprop(∃ P : IPropAt TestGF 2, P.1) := by
  iintro HQ
  iapply inv_alloc N ⊤ _ $$ [HQ]
  iexists ⟨Q, HasRank.fits⟩
  iexact HQ

/-- An invariant that stores an invariant: the outer body has the rank `Rank.succ r` of the
inner invariant, found by instance search, and is compared with a numeral by `rank_decide`. -/
example (P : IProp TestGF) [HasRank P 2] : HasRank (inv N (inv N P)) (Rank.succ (Rank.succ 2)) :=
  inferInstance

example : (Rank.succ (Rank.succ 2) : TestGF.I) = 4 := by rank_decide

/-- Both invariants are allocated, and opened with `iinv` one inside the other. -/
example (P Q : IProp TestGF) [HasRank P 2] : P ∗ (P -∗ P ∗ Q) ⊢ |={⊤}=> Q := by
  have h : (↑(N.@1) : CoPset) ⊆ ⊤ \ ↑(N.@2) := fun _ hp => CoPset.in_diff.2
    ⟨CoPset.mem_full, fun h => ndot_ne_disjoint N (show (1 : Nat) ≠ 2 by decide) _ ⟨hp, h⟩⟩
  iintro ⟨HP, Huse⟩
  imod inv_alloc (N.@1) ⊤ P $$ HP with #Hinner
  imod inv_alloc (N.@2) ⊤ (inv (N.@1) P) $$ Hinner with #Houter
  iinv Houter with #Hinner' Hclose
  iinv Hinner' with HP Hclose'
  icases Huse $$ HP with ⟨HP, HQ⟩
  imod Hclose' $$ HP
  imod Hclose $$ Hinner'
  imodintro
  iexact HQ

/-- Big operators: one invariant per element of a list, allocated under one update; the rank of
the body under the binder is found by instance search. -/
example (Φ : Nat → IProp TestGF) {r : TestGF.I} [∀ n, HasRank (Φ n) r] (l : List Nat) :
    ([∗list] n ∈ l, Φ n) ={⊤}=∗ [∗list] n ∈ l, inv (N.@n) (Φ n) := by
  iintro H
  iapply bigSepL_fupd
  iapply BigSepL.bigSepL_impl $$ H
  imodintro
  iintro %k %n %- HΦ
  iapply inv_alloc (N.@n) ⊤ (Φ n) $$ HΦ

end Invariants

/-! ## Pure facts under updates

With no later, a pure fact proved under an update holds: it is read off a hypothetical run while
the resources it used are kept. -/

section PureFacts

/-- A pure fact under a basic update is the fact. -/
example {φ : Prop} : (|==> ⌜φ⌝) ⊢@{IProp TestGF} ⌜φ⌝ := bupd_pure φ

/-- `fupd_pure_keep`: `R` proves `⌜φ⌝` under an update, and `R` is kept; the fact then is in the
Lean context. -/
example (R Q : IProp TestGF) {φ : Prop} (hR : R ⊢ |={⊤}=> ⌜φ⌝) (hQ : φ → ⊢ Q) :
    R ⊢ |={⊤}=> R ∗ Q := by
  iintro HR
  imod fupd_pure_keep (R := R) $$ [HR] with ⟨%hφ, HR⟩
  · isplitr
    · iintro HR
      iapply hR $$ HR
    · iexact HR
  imodintro
  iframe HR
  iapply hQ hφ

/-- `fupd_pure_forall`: a family of hypothetical runs gives the conjunction of their facts. -/
example (R : IProp TestGF) {φ : Nat → Prop} (hR : ∀ n, R ⊢ |={⊤}=> ⌜φ n⌝) :
    R ⊢ |={⊤}=> ⌜∀ n, φ n⌝ ∗ R := by
  iintro HR
  iapply fupd_pure_forall_keep
  iframe HR
  iintro %n HR
  iapply hR n $$ HR

example {φ : Nat → Prop} (h : ∀ n, ⊢@{IProp TestGF} |={⊤}=> ⌜φ n⌝) :
    ⊢@{IProp TestGF} |={⊤}=> ⌜∀ n, φ n⌝ := by
  iapply fupd_pure_forall
  iintro %n
  iapply h n

end PureFacts

section CancelableInvariants

variable {N : Namespace}

/-- A cancelable invariant is allocated, opened with `iinv` and half of its token, and cancelled
with the token joined again. -/
example (P : IProp TestGF) [Persistent P] {r : TestGF.I} [HasRank P r]
    (h : ↑N ⊆ (⊤ : CoPset)) : ⊢ P ={⊤}=∗ P ∗ P := by
  iintro HP
  imod CancelableInvariant.alloc ⊤ N P $$ HP with ⟨%γ, #Hinv, Htok⟩
  icases Htok with ⟨Htok1, Htok2⟩
  iinv Hinv $$ Htok1 with ⟨#HP, Htok1⟩ Hclose
  imod Hclose $$ [] with -
  · iexact HP
  icombine Htok1 Htok2 as Htok
  imod CancelableInvariant.cancel ⊤ h $$ Hinv Htok with HP'
  imodintro
  isplitr
  · iexact HP
  · iexact HP'

/-- The token is fractional. -/
example (γ : GName) (q1 q2 : Qp) :
    CancelableInvariant.own (GF := TestGF) γ (q1 + q2) ⊣⊢
      CancelableInvariant.own γ q1 ∗ CancelableInvariant.own γ q2 :=
  (CancelableInvariant.instFractionalOwn (GF := TestGF) γ).fractional q1 q2

end CancelableInvariants

/-! ## Names of the laws outside `namespace Lantana`

With `Iris` and `Lantana` both open, a law of the update has two candidates: Lantana's (exported
from `NoStepIndex.Mask`) and Iris-Lean's (over `BIFUpdate`, which has no instance here). A term
with its expected type resolves to Lantana's; `iapply` and `imod` find some of the names
ambiguous, and the qualified name resolves them. Inside `namespace Lantana` (as in
`LantanaTest.FUpd`) Lantana's names win. -/

section Resolution

variable {E E₁ E₂ : CoPset} {P Q : IProp TestGF}

example (h : P ⊢ Q) : (|={E₁,E₂}=> P) ⊢ |={E₁,E₂}=> Q := fupd_mono h

example : P ⊢ |={E}=> P := fupd_intro

example : (|={E₁,E₂}=> P) ∗ Q ⊢ |={E₁,E₂}=> P ∗ Q := fupd_frame_right

example (h : E₂ ⊆ E₁) : P ⊢ |={E₁,E₂}=> P := by
  iintro HP
  fail_if_success iapply fupd_mask_intro h
  iapply Lantana.fupd_mask_intro h
  iintro -
  iexact HP

example (h : E₂ ⊆ E₁) : P ⊢ |={E₁}=> P := by
  iintro HP
  fail_if_success imod fupd_mask_subseteq h with Hclose
  imod Lantana.fupd_mask_subseteq h with Hclose
  imod Hclose
  imodintro
  iexact HP

end Resolution

/-! The cancellation rule depends only on the standard axioms. -/

/--
info: 'Lantana.CancelableInvariant.cancel' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CancelableInvariant.cancel

end LantanaTest.IrisIdioms
