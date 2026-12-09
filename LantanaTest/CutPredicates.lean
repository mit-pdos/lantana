/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Flag
public import Lantana.HeapLang.Examples.TicketLock

/-! Tests that a predicate written outside a cut is the same inside it
(`letI := InvDomain.cut b`): a user's definition over forest predicates, an invariant and a
points-to, the flag `Flag.isFlag` and the lock `TicketLock.isFairLock` are framed, close the goal
and are given to a wand of the cut. -/

public section

namespace LantanaTest.CutPredicates

open Iris Iris.BI Iris.ProofMode Lantana NoStepIndex
open Lantana.HeapLang Lantana.HeapLang.Examples

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- A witness layer, a unit of fuel and an invariant keeping `x` at `0`. -/
noncomputable def held (N : Namespace) (x : Loc) (k : OblId) (ℓ : Layer) : IProp GF :=
  iprop(Wit.layer k ℓ ∗ Obl.fuel k ℓ 1 ∗ inv N (x ↦ some hl_val(#0)))

variable (b : GF.I) (N : Namespace) (x : Loc) (k : OblId) (ℓ : Layer) (Q : IProp GF)

/-! ## A user's definition

`imodintro` under a cut written in the statement takes the cut as a local instance: without one
no instance is found, and with the ambient domain the kernel rejects its term. -/

example :
    held N x k ℓ ∗ Q ⊢@{IProp GF} (letI := InvDomain.cut b; iprop(|={⊤}=> Q ∗ held N x k ℓ)) := by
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

/-! ## The flag -/

example : Flag.isFlag x k ℓ ∗ Q ⊢@{IProp GF}
    (letI := InvDomain.cut b; iprop(|={⊤}=> Q ∗ Flag.isFlag x k ℓ)) := by
  letI : InvDomain GF := InvDomain.cut b
  iintro ⟨H, HQ⟩
  imodintro
  iframe

example : Flag.isFlag x k ℓ ⊢@{IProp GF} (letI := InvDomain.cut b; Flag.isFlag x k ℓ) := by
  iintro H
  iexact H

example :
    Flag.isFlag x k ℓ ∗ (letI := InvDomain.cut b; iprop(Flag.isFlag x k ℓ -∗ |={⊤}=> Q))
      ⊢@{IProp GF} (letI := InvDomain.cut b; iprop(|={⊤}=> Q)) := by
  iintro ⟨H, HW⟩
  iapply HW $$ H

/-! ## The lock -/

section Lock
variable [TicketLock.TicketLockG GF] (tl : Val) (γ : TicketLock.TicketLockName) (R : IProp GF)
  {r : GF.I} [HasRank R r]

example : TicketLock.isFairLock tl γ R ∗ Q ⊢@{IProp GF}
    (letI := InvDomain.cut b; iprop(|={⊤}=> Q ∗ TicketLock.isFairLock tl γ R)) := by
  letI : InvDomain GF := InvDomain.cut b
  iintro ⟨H, HQ⟩
  imodintro
  iframe

example : TicketLock.isFairLock tl γ R ⊢@{IProp GF}
    (letI := InvDomain.cut b; TicketLock.isFairLock tl γ R) := by
  iintro H
  iexact H

example :
    TicketLock.isFairLock tl γ R ∗
        (letI := InvDomain.cut b; iprop(TicketLock.isFairLock tl γ R -∗ |={⊤}=> Q))
      ⊢@{IProp GF} (letI := InvDomain.cut b; iprop(|={⊤}=> Q)) := by
  iintro ⟨H, HW⟩
  iapply HW $$ H

end Lock

end LantanaTest.CutPredicates

end
