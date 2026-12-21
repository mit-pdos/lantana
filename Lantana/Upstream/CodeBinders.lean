/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import NoStepIndex.Model.Formula.Meaning

/-! # Codes of the quantifiers over data at the universe of the base

The package's codes of `∃ x : α, P x` and `∀ x : α, P x` over data `α : Type e`
(`HasCode.exists`, `HasCode.forall`, `NoStepIndex/Model/Formula/Meaning.lean`) are stated over a
base in `Type (max d e)`. Instance search reads `e` off `α` and solves `max ?d e` for the
universe of the base only when `e` is `0`: over a base in `Type 2`, data in `Type 1` (a layer, a
measure) leave `max ?d 1 =?= 2` and data in `Type 2` (fuel) `max ?d 2 =?= 2`, and no code is
found. Here the same two instances at the universes where `max d e` is the universe of the base:
data in that universe, and data one universe below it. With the package's instances, for data in
`Type`, they find a code for every universe of data that a base in `Type 1` or `Type 2` holds.
The code is the package's `Code.existsData` or `Code.forallData` at those universes, so that the
laws of the package apply to it as they are. The binders of the notation `code(…)` are
`Lantana/ProofMode/CodeBinders.lean`.

The package's `HasCode.exists` and `HasCode.forall` are over data, and the propositions that fit
at the rank of a level, the elements of its carrier, are not data of the base: here the two
instances over the carrier, by the quantifiers of the connectives over the type code `.carrier`.

## Main statements
`HasCode.existsAtBase`, `HasCode.forallAtBase`, `HasCode.existsBelowBase`,
`HasCode.forallBelowBase`, `HasCode.existsCarrier`, `HasCode.forallCarrier` -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI

universe d

section AtBase
variable {I : Type (d + 1)} [Rank I] {S A : Signature.{d + 1}} {B : Type d} [UCMRA B]
  {GF : Type (d + 1) → Type (d + 1)} [∀ X, UCMRA (GF X)] {r : I} {Ops : TyOps.{d}}
  {L : Level S A B GF r} [Connectives L (Ty.El (Ops := Ops))] {α : Type d}
  {P : α → IProp I B GF}

/-- The package's `HasCode.exists` over data in the universe of the base. -/
instance HasCode.existsAtBase [∀ x, HasCode L (P x)] : HasCode L iprop(∃ x, P x) :=
  HasCode.exists.{d, d}

/-- The package's `HasCode.forall` over data in the universe of the base. -/
instance HasCode.forallAtBase [∀ x, HasCode L (P x)] : HasCode L iprop(∀ x, P x) :=
  HasCode.forall.{d, d}

end AtBase

section BelowBase
variable {I : Type (d + 2)} [Rank I] {S A : Signature.{d + 2}} {B : Type (d + 1)} [UCMRA B]
  {GF : Type (d + 2) → Type (d + 2)} [∀ X, UCMRA (GF X)] {r : I} {Ops : TyOps.{d + 1}}
  {L : Level S A B GF r} [Connectives L (Ty.El (Ops := Ops))] {α : Type d}
  {P : α → IProp I B GF}

/-- The package's `HasCode.exists` over data one universe below the base. -/
instance HasCode.existsBelowBase [∀ x, HasCode L (P x)] : HasCode L iprop(∃ x, P x) :=
  HasCode.exists.{d + 1, d}

/-- The package's `HasCode.forall` over data one universe below the base. -/
instance HasCode.forallBelowBase [∀ x, HasCode L (P x)] : HasCode L iprop(∀ x, P x) :=
  HasCode.forall.{d + 1, d}

end BelowBase

section Carrier
variable {I : Type (d + 1)} [Rank I] {S A : Signature.{d + 1}} {B : Type d} [UCMRA B]
  {GF : Type (d + 1) → Type (d + 1)} [∀ X, UCMRA (GF X)] {r : I} {Ops : TyOps.{d}}
  {L : Level S A B GF r} [Connectives L (Ty.El (Ops := Ops))]
  {P : Carrier B GF r → IProp I B GF}

/-- An existential over the propositions that fit at the rank of the level, the elements of the
carrier, has a code when its body has one: the quantifier of the connectives over the type code
`.carrier`. -/
instance HasCode.existsCarrier [∀ x, HasCode L (P x)] : HasCode L iprop(∃ x, P x) :=
  ⟨Code.exists .carrier fun x => Code.ofHasCode (P x), rfl⟩

/-- A universal over the propositions that fit at the rank of the level has a code when its body
has one. -/
instance HasCode.forallCarrier [∀ x, HasCode L (P x)] : HasCode L iprop(∀ x, P x) :=
  ⟨Code.forall .carrier fun x => Code.ofHasCode (P x), rfl⟩

end Carrier

end Formula
end NoStepIndex

end
