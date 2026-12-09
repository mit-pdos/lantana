/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws

/-! Tests that a predicate written outside a cut is the same inside it
(`letI := InvDomain.cut b`): a
user's definition over forest predicates, an invariant and a points-to is framed, closes the
goal and is given to a wand of the cut. -/

public section

namespace LantanaTest.CutPredicates

open Iris Iris.BI Iris.ProofMode Lantana NoStepIndex
open Lantana.HeapLang

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- A witness layer, a unit of fuel and an invariant keeping `x` at `0`. -/
noncomputable def held (N : Namespace) (x : Loc) (k : OblId) (ℓ : Layer) : IProp GF :=
  iprop(Wit.layer k ℓ ∗ Obl.fuel k ℓ 1 ∗ inv N (x ↦ some hl_val(#0)))

variable (b : GF.I) (N : Namespace) (x : Loc) (k : OblId) (ℓ : Layer) (Q : IProp GF)

/-- `imodintro` takes the cut as a local instance: without it the kernel rejects its term. -/
example : held N x k ℓ ∗ Q ⊢@{IProp GF} (letI := InvDomain.cut b; iprop(|={⊤}=> Q ∗ held N x k ℓ)) := by
  letI : InvDomain GF := InvDomain.cut b
  iintro ⟨H, HQ⟩
  imodintro
  iframe

example : held N x k ℓ ⊢@{IProp GF} (letI := InvDomain.cut b; held N x k ℓ) := by
  iintro H
  iexact H

example :
    held N x k ℓ ∗ (letI := InvDomain.cut b; iprop(held N x k ℓ -∗ |={⊤}=> Q)) ⊢@{IProp GF}
      (letI := InvDomain.cut b; iprop(|={⊤}=> Q)) := by
  iintro ⟨H, HW⟩
  iapply HW $$ H

end LantanaTest.CutPredicates

end
