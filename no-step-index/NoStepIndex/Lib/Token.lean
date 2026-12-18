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

The first-order libraries (`Lib/Token.lean`, `Lib/GhostVar.lean`, `Lib/GhostMap.lean`,
`Lib/MonoNat.lean`) follow the heap's conventions: a rule is an entailment, with the arguments
that its premise or its hypotheses determine implicit, a class `…In` says that the ghost state of
a library is a component of the base, and `…R` is the algebra of a library; each declaration
names the declaration of Iris-Lean it ports when the names differ, by its attribute
`@[rocq_alias …]` when that declaration is an instance with no name.

Not ported: the instance `token_timeless` (the logic has no later), and the class `TokenG` of
Iris-Lean's ghost state, for which the component `Component (GenMap TokenR) B` stands.

## Main statements
`token_alloc_strong`, `token_alloc`, `token_exclusive` -/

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

/-- A token at a fresh name that satisfies the infinite predicate `P`. -/
theorem token_alloc_strong {P : GName → Prop} (hP : PredInfinite P) :
    ⊢ (|==> ∃ γ, ⌜P γ⌝ ∗ token γ : iProp B GF) :=
  (ownNamed_alloc_strong hP fun _ _ => (show ✓ (Excl.excl () : TokenR) from trivial) :
    ⊢ (|==> ∃ γ, ⌜P γ⌝ ∧ token γ : iProp B GF)).trans <|
      bupd_mono <| exists_mono fun _ => persistent_and_sep_mp

/-- A token at a fresh name outside the list `G` (Iris-Lean has none: its `token_alloc_strong`
at `PredInfinite.not_mem`). -/
theorem token_alloc_cofinite (G : List GName) :
    ⊢ (|==> ∃ γ, ⌜γ ∉ G⌝ ∗ token γ : iProp B GF) :=
  token_alloc_strong (PredInfinite.not_mem G)

/-- A token at a fresh name. -/
theorem token_alloc : ⊢ (|==> ∃ γ, token γ : iProp B GF) :=
  ownNamed_alloc fun _ => (show ✓ (Excl.excl () : TokenR) from trivial)

/-- There is only one token of each name. -/
theorem token_exclusive (γ : GName) : (token γ ∗ token γ : iProp B GF) ⊢ False :=
  ownNamed_op.2.trans <| ownNamed_valid.trans <| pure_elim' fun h =>
    absurd h.validN (exclusive0_l _)

/-- `icombine` on two tokens of one name gives `False` (Iris-Lean's instance
`@[rocq_alias token_combine_gives]`). -/
instance combineSepGives_token (γ : GName) :
    CombineSepGives (token γ : iProp B GF) (token γ) iprop(False) where
  combine_sep_gives := (token_exclusive γ).trans false_elim

end NoStepIndex

end
