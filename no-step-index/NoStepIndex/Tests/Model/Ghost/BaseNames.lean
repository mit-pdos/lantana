module

public import Iris.Algebra.Excl
public import Iris.ProofMode
public import NoStepIndex.Model.Ghost.Named
public import NoStepIndex.Model.Ghost.Labels

/-! # First-order ghost state with names

Exclusive tokens in the base, the first-order ghost state, under ghost names (`GenMap`): in any
base that has them, at the least rank, so that ghost state of every rank stores them, and in a
base with two components found by instance search. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Model.Ghost.BaseNames
open Iris Iris.BI Iris.ProofMode ORA

universe w u v

/-- A token: an exclusive element that holds a value of `α`. -/
abbrev Tok (α : Type w) : Type w := Excl (DiscreteO α)

/-! ## Tokens in any base that has them -/

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {α : Type w} [Component (GenMap (Tok α)) B]

/-- The token of the name `γ`, which holds `a`. -/
def tok (γ : GName) (a : α) : IProp I B GF := ownBaseNamed γ (Excl.excl ⟨a⟩ : Tok α)

theorem tok_alloc (a : α) : ⊢ (|==> ∃ γ, tok γ a : IProp I B GF) :=
  ownNamed_alloc fun _ => (show ✓ (Excl.excl ⟨a⟩ : Tok α) from trivial)

theorem tok_exclusive {γ : GName} {a b : α} : (tok γ a ∗ tok γ b : IProp I B GF) ⊢ False := by
  unfold tok
  refine ownNamed_op.2.trans (ownNamed_valid.trans (pure_elim' fun h => ?_))
  exact absurd h.validN (exclusive0_l _)

theorem tok_update {γ : GName} {a : α} (b : α) : (tok γ a : IProp I B GF) ⊢ |==> tok γ b :=
  ownNamed_update (Update.exclusive (show ✓ (Excl.excl ⟨b⟩ : Tok α) from trivial))

theorem fits_tok (r : I) (γ : GName) (a : α) : Fits r (tok γ a : IProp I B GF) :=
  fits_ownBaseNamed r γ _

instance hasRank_tok (γ : GName) (a : α) : HasRank (tok γ a : IProp I B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A token is storable at every rank, under every interpretation that reads native labels. -/
example {U : Type (max u v) → Type (max u v)} [NativeLabel U]
    {D : (r : I) → LabelAt B GF U r → IProp I B GF} [ReadsNative D]
    (r : I) (γ : GName) (a : α) : Storable D r (tok γ a) :=
  storable_of_fits (fits_tok r γ a)

end

/-! ## A base with two components -/

/-- A base with two components: the tokens of `Nat`, and the tokens of `Bool`. -/
abbrev TBase : Type := GenMap (Tok Nat) × GenMap (Tok Bool)

example : Component (GenMap (Tok Nat)) TBase := inferInstance
example : Component (GenMap (Tok Bool)) TBase := inferInstance

section
variable {I : Type u} [Rank I] {GF : Type u → Type u} [∀ X, UCMRA (GF X)]

example (γ γ' : GName) :
    HasRank (iprop(tok γ (3 : Nat) ∗ tok γ' true) : IProp I TBase GF) Rank.zero :=
  inferInstance

/-- Allocate a counter and a flag, then update both. -/
example : ⊢ (|==> ∃ γ γ', tok γ (1 : Nat) ∗ tok γ' true : IProp I TBase GF) := by
  imod tok_alloc (0 : Nat) with ⟨%γ, H⟩
  imod tok_alloc false with ⟨%γ', H'⟩
  imod tok_update 1 $$ H with H
  imod tok_update true $$ H' with H'
  imodintro
  iexists γ, γ'
  iframe H H'

/-- A counter and a flag may share a ghost name, being in different components; two counters
may not. -/
example (γ : GName) :
    (tok γ (1 : Nat) ∗ tok γ true ∗ tok γ (2 : Nat) : IProp I TBase GF) ⊢ False := by
  iintro ⟨H, -, H'⟩
  iapply tok_exclusive
  iframe H H'

end

end Tests.Model.Ghost.BaseNames
end NoStepIndex

end
