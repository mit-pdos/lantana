/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import NoStepIndex.Model.Formula.Meaning

/-! # The codes of the big separating conjunctions over a finite set and over a finite map

The package gives a code to a big separating conjunction over a list (`HasCode.bigSepL`,
`NoStepIndex/Model/Formula/Meaning.lean`). A big separating conjunction over a finite set is the
one over the list of its elements, and one over a finite map the one over the list of its
bindings, so each has that code.

## Main statements
`HasCode.bigSepS`, `HasCode.bigSepM` -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI

universe u v

namespace HasCode
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {L : Level S A B GF r}
  {TyCode : Type (max u v)} {El : Type (max u v) → TyCode → Type (max u v)} [Connectives L El]

/-- A big separating conjunction over a finite set has the code of the big separating
conjunction over the list of its elements. -/
noncomputable instance bigSepS {α : Type _} {X : Type _} [Iris.Std.FiniteSet X α]
    {P : α → IProp I B GF} [∀ x, HasCode L (P x)] (s : X) :
    HasCode L iprop([∗set] x ∈ s, P x) :=
  ⟨Code.bigSepL (fun x => Code.ofHasCode (P x)) (Iris.Std.toList s), rfl⟩

/-- A big separating conjunction over a finite map has the code of the big separating
conjunction over the list of its bindings. -/
noncomputable instance bigSepM {K V : Type _} {M : Type _ → Type _}
    [Iris.Std.LawfulFiniteMap M K] {P : K → V → IProp I B GF} [∀ k v, HasCode L (P k v)]
    (m : M V) : HasCode L iprop([∗map] k ↦ v ∈ m, P k v) :=
  ⟨Code.bigSepL (fun kv : K × V => Code.ofHasCode (P kv.1 kv.2)) (Iris.Std.toList m), rfl⟩

end HasCode

end Formula
end NoStepIndex

end
