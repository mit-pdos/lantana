/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Trace.Cameras

/-! # Tests of the idioms of Iris-Lean proofs over Lantana's fancy update

At the closed world of `LantanaTest.Trace.Cameras`, with the namespaces of such a proof opened
and the names unqualified: invariants whose body's rank is found by instance search or needs a
hint, an invariant that stores an invariant, big operators, pure facts read under updates,
cancelable invariants, and which law names resolve outside `namespace Lantana`.
See `Lantana/BaseLogic/`. -/

namespace LantanaTest.BaseLogic

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana

/-- The closed world. -/
noncomputable abbrev TestGF : WorldSig := Trace.Cameras.modelSig Empty Empty Empty Empty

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

/-- Allocate ghost state and an invariant over it with no rank written; open it with `iinv` and
read the agreement. -/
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

/-- A body that quantifies over all propositions has no rank; over `IPropAt TestGF r` (the
propositions that fit at `r`) it has the rank `r`. Under `inv`, a numeral rank in the raw subtype
`{P // Fits r P}` is elaborated before its type is known; `IPropAt` names the world first. -/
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

/-- An invariant that stores an invariant: instance search finds the rank `Rank.succ r` of the
inner invariant, and `rank_decide` compares it with a numeral. -/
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

example {φ : Prop} : (|==> ⌜φ⌝) ⊢@{IProp TestGF} ⌜φ⌝ := bupd_pure φ

/-- `fupd_pure_keep`: the fact goes to the Lean context and `R` is kept. -/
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

/-- A family of hypothetical runs gives the conjunction of their facts. -/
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

example (γ : GName) (q1 q2 : Qp) :
    (CancelableInvariant.own γ (q1 + q2) : IProp TestGF) ⊣⊢
      CancelableInvariant.own γ q1 ∗ CancelableInvariant.own γ q2 :=
  (CancelableInvariant.instFractionalOwn γ).fractional q1 q2

end CancelableInvariants

/-! ## Names of the laws outside `namespace Lantana`

A law of the update has two candidates, Lantana's and Iris-Lean's (over `BIFUpdate`, with no
instance here): a term with its expected type resolves to Lantana's; `iapply` and `imod` find
some names ambiguous, and the qualified name resolves them. -/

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

end LantanaTest.BaseLogic
