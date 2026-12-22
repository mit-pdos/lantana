/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.World

/-! # Tests of the ticket locks

For `TicketLock`, `TicketLockMono` and `TicketLock2`: the programs, a world with the cameras of
each lock (the layer-valued cameras in `Type 1`, the others lifted to it) and the instances of
the world of the examples, the ranks of each lock at a protected resource of any rank, and, for
`TicketLock`, starvation freedom from release progress and a monotone `next`.
See `docs/paper-correspondence.md`, §6. -/

namespace LantanaTest.HeapLang.Examples.TicketLock

open Iris Iris.Std Lantana Lantana.HeapLang Lantana.HeapLang.Examples
open scoped Lantana.TrProp

noncomputable section

/-! ## `TicketLock` -/

section TicketLock
open Lantana.HeapLang.Examples.TicketLock

/-- `acquire` takes a ticket and spins on `curr`. -/
example : TicketLock.acquire = hl_val(λ lnc, let next := fst(lnc); let curr := snd(lnc);
    let my := faa(next, #1); (rec loop _ := if !curr = my then #() else loop #()) #()) := rfl

/-- `delete` increments `curr` as `release` does, then frees both cells. -/
example : TicketLock.delete = hl_val(λ lnc, let next := fst(lnc); let curr := snd(lnc);
    curr ← !curr + #1; free(next); free(curr)) := rfl

/-- The cameras of the ticket lock (slots `0`–`4`), in `Type 1`. -/
def tlG : GSig.{1} := fun
  | 0 => ⟨HeapView Int (Agree (DiscreteO TicketInfo)) IntMap⟩
  | 1 => ⟨ULift.{1} (HeapView Int (Agree (DiscreteO (Option OblId))) IntMap)⟩
  | 2 => ⟨ULift.{1} (GhostVarR Int)⟩
  | 3 => ⟨AuthMra (α := Layer) (· ≤ ·)⟩
  | 4 => ⟨ULift.{1} (GhostVarR Unit)⟩
  | _ => ⟨ULift.{1} Unit⟩

/-- A world with the cameras of the ticket lock. -/
abbrev TLGF : WorldSig.{0} := WorldSig.closed tlG

instance : TicketLockG TLGF where
  ticketG := ⟨(ElemG.ofEq 0 rfl : ElemG TLGF (HeapView Int (Agree (DiscreteO TicketInfo)) IntMap))⟩
  oblG := ⟨(ElemG.ofEqLift 1 rfl :
    ElemG TLGF (HeapView Int (Agree (DiscreteO (Option OblId))) IntMap))⟩
  tokenG := { elemG := ElemG.ofEqLift 2 rfl }
  configG := ElemG.ofEq 3 rfl
  aliveG := { elemG := ElemG.ofEqLift 4 rfl }

/-- The world of the examples has the cameras of the ticket lock. -/
example (Idx : Type) : TicketLockG (ExFairGF Idx) := inferInstance

section Ranks
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [TicketLockG GF]
  [FairChoices Idx]

example (tl : Val) (γ : TicketLockName) (l : Loc) (v : Val) :
    HasRank (isFairLockAlive (GF := GF) tl γ iprop(l ↦ some v))
      (Rank.succ (Rank.succ Rank.zero)) :=
  inferInstance

example (tl tl' : Val) (γ γ' : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    HasRank (isFairLock tl γ (isFairLock tl' γ' R))
      (Rank.succ (Rank.succ (Rank.succ (Rank.succ r)))) :=
  inferInstance

end Ranks

/-- A lock that cannot be deleted makes progress, and with a monotone `next` every pending
ticket is served. -/
example (tl : Val) (τ : Trace (EventCfg Exp State Empty)) (h : aliveFairLockTrSpec tl τ)
    (hmon : ∀ next curr : Loc, tl = vLock next curr → nextMonotone next τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ starvationFree next curr τ := by
  obtain ⟨next, curr, htl, hrp⟩ := aliveFairLock_releaseProgress tl τ h
  exact ⟨next, curr, htl, releaseProgress_starvationFree next curr τ hrp (hmon next curr htl)⟩

end TicketLock

end

end LantanaTest.HeapLang.Examples.TicketLock
