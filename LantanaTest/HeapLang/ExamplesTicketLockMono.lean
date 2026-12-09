/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana
public import Lantana.HeapLang.Examples.TicketLockMono
public import Lantana.HeapLang.Examples.World

/-! Tests of the ticket lock with a monotone `next`: a world with its cameras (the class
`TicketLockMonoG` can be instantiated: the five cameras of `TicketLock` and the monotone
naturals that carry the monotone integers), the instances of the world of the examples, the
coercion of the ghost names, the ranks of the lock at a protected resource of any rank,
starvation freedom with no hypothesis about `next`, and the axioms of the specifications. -/

namespace LantanaTest.HeapLang.ExamplesTicketLockMono

open Iris Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.HeapLang.Examples
  Lantana.HeapLang.Examples.TicketLockMono
open Lantana.HeapLang.Examples.TicketLock (TicketInfo TMap vLock)
open scoped Lantana.TrProp

noncomputable section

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
abbrev TLMGF : WorldSig.{1} := WorldSig.closed tlmG

instance : TicketLockMonoG TLMGF where
  ticketG := ⟨(ElemG.ofEq 0 rfl : ElemG TLMGF (HeapView Int (Agree (DiscreteO TicketInfo)) TMap))⟩
  oblG := ⟨(ElemG.ofEqLift 1 rfl :
    ElemG TLMGF (HeapView Int (Agree (DiscreteO (Option OblId))) TMap))⟩
  tokenG := { elemG := ElemG.ofEqLift 2 rfl }
  configG := ElemG.ofEq 3 rfl
  aliveG := { elemG := ElemG.ofEqLift 4 rfl }
  monoG := ⟨{ elem := ElemG.ofEqLift 5 rfl, name := 0 }⟩

/-- The world of the examples has the cameras of both ticket locks. -/
example (Idx : Type) : TicketLock.TicketLockG (ExFairGF Idx) := inferInstance

example (Idx : Type) : TicketLockMonoG (ExFairGF Idx) := inferInstance

/-- The ghost names extend those of `TicketLock`, whose ghost state is reused through the
coercion. -/
example (γ : TicketLockMono.TicketLockName) : (γ : TicketLock.TicketLockName).γa = γ.γa := rfl

section Ranks
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockMonoG GF]
  [FairChoices Idx]

/-- The registration of the mono cell has rank one. -/
example (γm : GName) (next : Loc) (v : Int) :
    HasRank (nextGe (GF := GF) γm next v) (Rank.succ Rank.zero) :=
  inferInstance

/-- The lock invariant has rank one more than the protected resource, as in `TicketLock`, even
if the resource has rank zero. -/
example (γt γo γc γm : GName) (next curr l : Loc) (v : Val) :
    HasRank (lockInvAlive (GF := GF) γt γo γc γm next curr iprop(l ↦ some v))
      (Rank.succ Rank.zero) :=
  inferInstance

/-- A lock protecting a resource of rank `r` has rank `r + 2`. -/
example (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    HasRank (isFairLockAlive tl γ R) (Rank.succ (Rank.succ r)) :=
  inferInstance

end Ranks

/-- A lock that cannot be deleted is starvation free, with no hypothesis about `next` (compare
`LantanaTest.HeapLang.ExamplesTicketLock`, where `next` is assumed monotone). -/
example (tl : Val) (τ : Trace (EventCfg Exp State Empty)) (h : aliveFairLockTrSpec tl τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ TicketLock.starvationFree next curr τ :=
  aliveFairLock_starvationFree tl τ h

/-! The specifications depend only on the standard axioms. -/

/--
info: 'Lantana.HeapLang.Examples.TicketLockMono.acquire_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms acquire_spec

/--
info: 'Lantana.HeapLang.Examples.TicketLockMono.release_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms release_spec

/--
info: 'Lantana.HeapLang.Examples.TicketLockMono.delete_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms delete_spec

/--
info: 'Lantana.HeapLang.Examples.TicketLockMono.init_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms init_spec

/--
info: 'Lantana.HeapLang.Examples.TicketLockMono.guar_isFairLockAlive' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms guar_isFairLockAlive

/--
info: 'Lantana.HeapLang.Examples.TicketLockMono.aliveFairLock_starvationFree' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aliveFairLock_starvationFree

end

end LantanaTest.HeapLang.ExamplesTicketLockMono
