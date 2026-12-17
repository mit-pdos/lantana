module

public import Iris.Algebra.Excl
public import Iris.ProofMode
public import NoStepIndex.Model.Ghost.Named
public import NoStepIndex.Model.Ghost.Labels
public import NoStepIndex.Examples.Model.Ranks.Naturals

/-! # First-order ghost state with names

The base `B` of the world is first-order ghost state (`docs/two-foundations.md` §2): it holds no
proposition, and owning it fits at every rank. A library asks that its algebra be a component of
the base (`Component A B`), and with names the component is the finite maps from ghost names to
the algebra (`BNamed A`). The file tests exclusive tokens in any base that has them, their least
rank, so that ghost state of any rank can store them, and a base with two components, a counter
and a flag, found by instance search. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Ghost.BaseNames
open Iris Iris.BI Iris.ProofMode ORA

universe w u v

/-- A token: an exclusive element that holds a value of `α`. -/
abbrev Tok (α : Type w) : Type w := Excl (DiscreteO α)

/-! ## Tokens in any base that has them -/

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {α : Type w} [Component (BNamed (Tok α)) B]

/-- The token of the name `γ`, which holds `a`. -/
def tok (γ : GName) (a : α) : IProp I B GF := ownBaseNamed γ (Excl.excl ⟨a⟩ : Tok α)

theorem tok_alloc (a : α) : ⊢ (|==> ∃ γ, tok γ a : IProp I B GF) :=
  ownNamed_alloc fun _ => (show ✓ (Excl.excl ⟨a⟩ : Tok α) from trivial)

theorem tok_exclusive {γ : GName} {a b : α} : (tok γ a ∗ tok γ b : IProp I B GF) ⊢ False := by
  unfold tok
  refine ownNamed_op.2.trans (ownNamed_valid.trans (pure_elim' fun h => ?_))
  exact absurd h.validN (exclusive0_l (x := (Excl.excl ⟨a⟩ : Tok α)) _)

theorem tok_update {γ : GName} {a : α} (b : α) : (tok γ a : IProp I B GF) ⊢ |==> tok γ b :=
  ownNamed_update (Update.exclusive (show ✓ (Excl.excl ⟨b⟩ : Tok α) from trivial))

theorem fits_tok (r : I) (γ : GName) (a : α) : Fits r (tok γ a : IProp I B GF) :=
  fits_ownBaseNamed r γ _

instance hasRank_tok (γ : GName) (a : α) : HasRank (tok γ a : IProp I B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A token can be stored by ghost state of any rank, as a proposition of lower rank, under
every interpretation that reads native labels. -/
example {U : Type (max u v) → Type (max u v)} [NativeLabel U]
    {D : (r : I) → LabelAt B GF U r → IProp I B GF} [ReadsNative D]
    (r : I) (γ : GName) (a : α) : Storable D r (tok γ a) :=
  storable_of_fits (fits_tok r γ a)

end

/-! ## A base with two components -/

/-- A base with two components: the tokens of `Nat`, and the tokens of `Bool`. -/
abbrev TBase : Type := BNamed (Tok Nat) × BNamed (Tok Bool)

example : Component (BNamed (Tok Nat)) TBase := inferInstance
example : Component (BNamed (Tok Bool)) TBase := inferInstance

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

end Ghost.BaseNames
end NoStepIndex

end
