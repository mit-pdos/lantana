module

public import Iris.Algebra.Excl
public import Iris.ProofMode
public import NoStepIndex.Model.Ghost.Base
public import NoStepIndex.Model.Ghost.Labels

/-! # First-order ghost state with names

The base `B` of the world is first-order ghost state: it holds no proposition, and owning it fits
at every rank. It has the structure of the ghost state of the ranks. A library asks that its
algebra be a component of the base (`BaseIn A B`), and the base of a development is the product
of the algebras of its libraries. With names, the component is the finite maps from ghost names
to the algebra (`BNamed A`), `ownBaseNamed γ a` owns `a` under the name `γ`, and a fresh name
is allocated for any valid element (`ownBaseNamed_alloc`).

* *Tokens.* `Tok α` is an exclusive element that holds a value of `α`, and `tok γ a` owns the
  token of the name `γ`, which holds `a`. A token is allocated at a fresh name (`tok_alloc`), it
  is exclusive (`tok_exclusive`), and its owner changes its value (`tok_update`). These hold in
  every base that has the tokens of `α` as a component.
* *Rank.* A token fits at every rank (`fits_tok`) and has the least rank, `Rank.zero`, for rank
  inference (`hasRank_tok`), so ghost state of any rank can store it, as a proposition of lower
  rank. Ghost state at a rank has the rank above it (`HasRank.own`); the base does not.
* *A base with two components.* `TBase` is the product of the tokens of `Nat` and the tokens of
  `Bool`. Instance search finds each component, a counter and a flag are allocated at names of
  their own, and both are updated. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace BaseNames
open Iris Iris.BI Iris.ProofMode ORA

universe w u v

/-- A token: an exclusive element that holds a value of `α`. -/
abbrev Tok (α : Type w) : Type w := Excl (DiscreteO α)

/-! ## Tokens in any base that has them -/

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {α : Type w} [BaseIn (BNamed (Tok α)) B]

/-- The token of the name `γ`, which holds `a`. -/
def tok (γ : GName) (a : α) : IProp I B GF := ownBaseNamed γ (Excl.excl ⟨a⟩ : Tok α)

/-- A token is allocated at a fresh name. -/
theorem tok_alloc (a : α) : ⊢ (|==> ∃ γ, tok γ a : IProp I B GF) :=
  ownBaseNamed_alloc (show ✓ (Excl.excl ⟨a⟩ : Tok α) from trivial)

/-- A token is exclusive: two tokens of one name are not valid together. -/
theorem tok_exclusive {γ : GName} {a b : α} : (tok γ a ∗ tok γ b : IProp I B GF) ⊢ False := by
  unfold tok
  refine ownBaseNamed_op.2.trans (ownBaseNamed_valid.trans (pure_elim' fun h => ?_))
  exact absurd h.validN (exclusive0_l (x := (Excl.excl ⟨a⟩ : Tok α)) _)

/-- The owner of a token changes its value. -/
theorem tok_update {γ : GName} {a : α} (b : α) : (tok γ a : IProp I B GF) ⊢ |==> tok γ b :=
  ownBaseNamed_update (Update.exclusive (show ✓ (Excl.excl ⟨b⟩ : Tok α) from trivial))

/-- A token fits at every rank. -/
theorem fits_tok (r : I) (γ : GName) (a : α) : Fits r (tok γ a : IProp I B GF) :=
  fits_ownBaseNamed r γ _

/-- A token has the least rank. -/
instance hasRank_tok (γ : GName) (a : α) : HasRank (tok γ a : IProp I B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A token can be stored by ghost state of any rank, as a proposition of lower rank, whatever
the interpretation of names. -/
example {U : Type (max u v) → Type (max u v)} {D : (r : I) → U (Carrier B GF r) → IProp I B GF}
    (r : I) (γ : GName) (a : α) : Storable D r (tok γ a) :=
  storable_of_fits (fits_tok r γ a)

end

/-! ## A base with two components -/

/-- A base with two components: the tokens of `Nat`, and the tokens of `Bool`. -/
abbrev TBase : Type := BNamed (Tok Nat) × BNamed (Tok Bool)

example : BaseIn (BNamed (Tok Nat)) TBase := inferInstance
example : BaseIn (BNamed (Tok Bool)) TBase := inferInstance

section
variable {GF : Type → Type} [∀ X, UCMRA (GF X)]

/-- A counter and a flag, each with the least rank, found by instance search. -/
example (γ γ' : GName) :
    HasRank (iprop(tok γ (3 : Nat) ∗ tok γ' true) : IProp Nat TBase GF) Rank.zero :=
  inferInstance

/-- Allocate a counter at `0` and a flag at `false`, at names of their own, then set the counter
to `1` and the flag to `true`. -/
example : ⊢ (|==> ∃ γ γ', tok γ (1 : Nat) ∗ tok γ' true : IProp Nat TBase GF) := by
  imod tok_alloc (I := Nat) (B := TBase) (GF := GF) (0 : Nat) with ⟨%γ, H⟩
  imod tok_alloc (I := Nat) (B := TBase) (GF := GF) false with ⟨%γ', H'⟩
  imod tok_update 1 $$ H with H
  imod tok_update true $$ H' with H'
  imodintro
  iexists γ, γ'
  isplitl [H]
  · iexact H
  · iexact H'

/-- A counter and a flag may have the same ghost name: they are in different components. Two
counters may not. -/
example (γ : GName) :
    (tok γ (1 : Nat) ∗ tok γ true ∗ tok γ (2 : Nat) : IProp Nat TBase GF) ⊢ False := by
  iintro ⟨H, -, H'⟩
  iapply tok_exclusive
  isplitl [H]
  · iexact H
  · iexact H'

end

end BaseNames
end NoStepIndex

end

end
