module

public import Iris.Algebra.Excl
public import Iris.ProofMode
public import NoStepIndex.ProgramLogic.IProp
public import NoStepIndex.Model.Ghost.Named

/-! # Tokens

Iris-Lean's tokens (`Iris.Instances.Lib.Token`) in the base, at `iProp B GF`: `token γ` owns the
token named `γ`, and there is only one (`token_exclusive`). The base has the tokens when the finite
maps from ghost names to Iris-Lean's exclusive unit are a component of it
(`Component (GenMap TokenR) B`), which instance search finds in a product of algebras. A token is
first-order: it has the rank `Rank.zero`, so an invariant of any rank stores it.

## Main statements
`token_alloc`, `token_exclusive` -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA

/-- The algebra of a token: Iris-Lean's exclusive unit. -/
abbrev TokenR : Type := Excl Unit

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  [Component (GenMap TokenR) B]

/-- The token named `γ`. -/
def token (γ : GName) : iProp B GF :=
  ownBaseNamed γ (Excl.excl () : TokenR)

/-- A token lives in the base, so it fits at every rank. -/
instance HasRank.token (γ : GName) : HasRank (token γ : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A token at a fresh name. -/
theorem token_alloc : ⊢ (|==> ∃ γ, token γ : iProp B GF) :=
  ownNamed_alloc fun _ => (show ✓ (Excl.excl () : TokenR) from trivial)

/-- There is only one token of each name. -/
theorem token_exclusive (γ : GName) : (token γ ∗ token γ : iProp B GF) ⊢ False :=
  ownNamed_op.2.trans <| ownNamed_valid.trans <| pure_elim' fun h =>
    absurd h.validN (exclusive0_l _)

/-- `icombine` on two tokens of one name gives `False`. -/
instance combineSepGives_token (γ : GName) :
    CombineSepGives (token γ : iProp B GF) (token γ) iprop(False) where
  combine_sep_gives := (token_exclusive γ).trans false_elim

end NoStepIndex

end
