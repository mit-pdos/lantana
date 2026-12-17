/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.World
public import Lantana.HeapLang.Examples.TicketLock2Client

/-! # Tests of the ticket locks

For `TicketLock`, `TicketLockMono` and `TicketLock2`: the programs, a world with the cameras of
each lock (the layer-valued cameras in `Type 1`, the others lifted to it) and the instances of
the world of the examples, the ranks of each lock at a protected resource of any rank, and, for
`TicketLock`, starvation freedom from release progress and a monotone `next`. -/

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
  | 0 => ⟨HeapView Int (Agree (DiscreteO TicketInfo)) TMap⟩
  | 1 => ⟨ULift.{1} (HeapView Int (Agree (DiscreteO (Option OblId))) TMap)⟩
  | 2 => ⟨ULift.{1} (GhostVarR Int)⟩
  | 3 => ⟨AuthMra (α := Layer) (· ≤ ·)⟩
  | 4 => ⟨ULift.{1} (GhostVarR Unit)⟩
  | _ => ⟨ULift.{1} Unit⟩

/-- A world with the cameras of the ticket lock. -/
abbrev TLGF : WorldSig.{0} := WorldSig.closed tlG

instance : TicketLockG TLGF where
  ticketG := ⟨(ElemG.ofEq 0 rfl : ElemG TLGF (HeapView Int (Agree (DiscreteO TicketInfo)) TMap))⟩
  oblG := ⟨(ElemG.ofEqLift 1 rfl :
    ElemG TLGF (HeapView Int (Agree (DiscreteO (Option OblId))) TMap))⟩
  tokenG := { elemG := ElemG.ofEqLift 2 rfl }
  configG := ElemG.ofEq 3 rfl
  aliveG := { elemG := ElemG.ofEqLift 4 rfl }

/-- The world of the examples has the cameras of the ticket lock. -/
example (Idx : Type) : TicketLockG (ExFairGF Idx) := inferInstance

section Ranks
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [TicketLockG GF]
  [FairChoices Idx]

/-- A lock protecting a cell has rank two. -/
example (tl : Val) (γ : TicketLockName) (l : Loc) (v : Val) :
    HasRank (isFairLockAlive (GF := GF) tl γ iprop(l ↦ some v))
      (Rank.succ (Rank.succ Rank.zero)) :=
  inferInstance

/-- A lock protecting a lock that protects a resource of rank `r` has rank `r + 4`. -/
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

/-! ## `TicketLockMono` -/

section TicketLockMono
open Lantana.HeapLang.Examples.TicketLockMono
open Lantana.HeapLang.Examples.TicketLock (TicketInfo TMap)

/-- The cameras of the ticket lock (slots `0`–`4`) and the monotone naturals (slot `5`), in
`Type 1`. -/
def tlmG : GSig.{1} := fun
  | 0 => ⟨HeapView Int (Agree (DiscreteO TicketInfo)) TMap⟩
  | 1 => ⟨ULift.{1} (HeapView Int (Agree (DiscreteO (Option OblId))) TMap)⟩
  | 2 => ⟨ULift.{1} (GhostVarR Int)⟩
  | 3 => ⟨AuthMra (α := Layer) (· ≤ ·)⟩
  | 4 => ⟨ULift.{1} (GhostVarR Unit)⟩
  | 5 => ⟨ULift.{1} MonoNat⟩
  | _ => ⟨ULift.{1} Unit⟩

/-- A world with the cameras of the ticket lock with a monotone `next`. -/
abbrev TLMGF : WorldSig.{0} := WorldSig.closed tlmG

instance : TicketLockMonoG TLMGF where
  ticketG := ⟨(ElemG.ofEq 0 rfl : ElemG TLMGF (HeapView Int (Agree (DiscreteO TicketInfo)) TMap))⟩
  oblG := ⟨(ElemG.ofEqLift 1 rfl :
    ElemG TLMGF (HeapView Int (Agree (DiscreteO (Option OblId))) TMap))⟩
  tokenG := { elemG := ElemG.ofEqLift 2 rfl }
  configG := ElemG.ofEq 3 rfl
  aliveG := { elemG := ElemG.ofEqLift 4 rfl }
  monoG := ⟨{ elem := ElemG.ofEqLift 5 rfl, name := 0 }⟩

/-- The world of the examples has the cameras of the lock with a monotone `next`. -/
example (Idx : Type) : TicketLockMonoG (ExFairGF Idx) := inferInstance

/-- The ghost names extend those of `TicketLock`, whose ghost state is reused through the
coercion. -/
example (γ : TicketLockMono.TicketLockName) : (γ : TicketLock.TicketLockName).γa = γ.γa := rfl

section Ranks
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockMonoG GF] [FairChoices Idx]

/-- The registration of the mono cell has rank one. -/
example (γm : GName) (next : Loc) (v : Int) :
    HasRank (nextGe (GF := GF) γm next v) (Rank.succ Rank.zero) :=
  inferInstance

/-- The lock invariant has rank one more than the protected resource, as in `TicketLock`, even
if the resource has rank zero. -/
example (γt γo γc γm : GName) (next curr l : Loc) (v : Val) :
    HasRank (TicketLock.lockInvAlive (GF := GF) (monoCell γm) γt γo γc next curr
      iprop(l ↦ some v)) (Rank.succ Rank.zero) :=
  inferInstance

/-- A lock protecting a resource of rank `r` has rank `r + 2`. -/
example (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    HasRank (isFairLockAlive tl γ R) (Rank.succ (Rank.succ r)) :=
  inferInstance

end Ranks

end TicketLockMono

/-! ## `TicketLock2` -/

section TicketLock2

/-- `release` increments the ticket being served. -/
example : TicketLock2.release = hl_val(λ lnc, let curr := snd(lnc); curr ← !curr + #1) := rfl

/-- The client acquires and releases a new lock, and returns `42`. -/
example : TicketLock2Client.main = hl_val(λ _,
    let l := v(&TicketLock2.init) #();
    v(&TicketLock2.acquire) l;
    v(&TicketLock2.release) l;
    #42) := rfl

/-- The world of the examples has the cameras of the lock. -/
example : TicketLock2.TicketLock2G ExGF := inferInstance

section Ranks
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock2.TicketLock2G GF] [FairChoices Idx]

/-- A lock protecting a cell has rank two. -/
example (tl : Val) (γ : TicketLock2.TicketLockName) (l : Loc) (v : Val) :
    HasRank (TicketLock2.isFairLock (GF := GF) tl γ iprop(l ↦ some v))
      (Rank.succ (Rank.succ Rank.zero)) :=
  inferInstance

/-- The lock token of a lock protecting a resource of rank `r` has rank `r + 1`. -/
example (tl : Val) (γ : TicketLock2.TicketLockName) (κu : OblId) (R : IProp GF) {r : GF.I}
    [HasRank R r] : HasRank (TicketLock2.lockToken tl γ κu R) (Rank.succ r) :=
  inferInstance

end Ranks

end TicketLock2

end

end LantanaTest.HeapLang.Examples.TicketLock
