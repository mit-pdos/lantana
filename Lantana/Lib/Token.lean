/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.Excl
public import Iris.ProofMode
public import Lantana.IProp
public import NoStepIndex.Model.Ghost.Named

/-! # Tokens

The package's `NoStepIndex.Lib.Token` at Lantana's universes, a base in `Type 2`.
Iris-Lean's tokens (`Iris.Instances.Lib.Token`) in the base: `token γ` owns the token named `γ`,
and there is only one. The base has them when the finite maps from ghost names to the exclusive
unit are a component of it (`Component (GenMap TokenR) B`, in place of Iris-Lean's `TokenG`). A
token has the rank zero, so an invariant of any rank stores it. A declaration of `Lib/` names the
one of Iris-Lean that it ports when the names differ beyond camel case (`ghost_var_agree` is
`ghostVar_agree`), by its attribute `@[rocq_alias …]` when that one is an instance with no name.

## Main statements
`token_alloc_strong`, `token_alloc`, `token_exclusive` -/

@[expose] public section

namespace Lantana
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex

/-- The algebra of a token: Iris-Lean's exclusive unit. -/
abbrev TokenR : Type := Excl Unit

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  [Component (GenMap TokenR) B]

/-- The token named `γ`. -/
def token (γ : GName) : iProp B GF :=
  ownBaseNamed γ (Excl.excl () : TokenR)

instance HasRank.token (γ : GName) : HasRank (token γ : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

theorem token_alloc_strong {P : GName → Prop} (hP : PredInfinite P) :
    ⊢ (|==> ∃ γ, ⌜P γ⌝ ∗ token γ : iProp B GF) :=
  ownBaseNamed_alloc_strong hP (show ✓ (Excl.excl () : TokenR) from trivial)

theorem token_alloc_cofinite (G : List GName) :
    ⊢ (|==> ∃ γ, ⌜γ ∉ G⌝ ∗ token γ : iProp B GF) :=
  token_alloc_strong (PredInfinite.not_mem G)

theorem token_alloc : ⊢ (|==> ∃ γ, token γ : iProp B GF) :=
  ownBaseNamed_alloc (show ✓ (Excl.excl () : TokenR) from trivial)

theorem token_exclusive (γ : GName) : (token γ ∗ token γ : iProp B GF) ⊢ False :=
  ownNamed_valid_op.trans <| pure_elim' fun h =>
    absurd h.validN (exclusive0_l _)

/-- `icombine` on two tokens of one name (Iris-Lean's instance
`@[rocq_alias token_combine_gives]`). -/
instance combineSepGives_token (γ : GName) :
    CombineSepGives (token γ : iProp B GF) (token γ) iprop(False) where
  combine_sep_gives := (token_exclusive γ).trans false_elim

end Lantana

end
