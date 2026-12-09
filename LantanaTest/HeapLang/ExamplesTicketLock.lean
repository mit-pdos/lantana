/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana
public import Lantana.HeapLang.Examples.TicketLock

/-! Tests of the ticket lock: its program, a world with its cameras (the class `TicketLockG` can
be instantiated, with the layer-valued cameras in `Type 1` and the others lifted to it), the
ranks of the lock at a protected resource of any rank, the trace-level corollaries, and the
axioms of the specifications. -/

namespace LantanaTest.HeapLang.ExamplesTicketLock

open Iris Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.HeapLang.Examples
  Lantana.HeapLang.Examples.TicketLock
open scoped Lantana.TrProp

noncomputable section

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
abbrev TLGF : WorldSig.{1} := WorldSig.closed tlG

instance : TicketLockG TLGF where
  ticketG := ⟨(ElemG.ofEq 0 rfl : ElemG TLGF (HeapView Int (Agree (DiscreteO TicketInfo)) TMap))⟩
  oblG := ⟨(ElemG.ofEqLift 1 rfl :
    ElemG TLGF (HeapView Int (Agree (DiscreteO (Option OblId))) TMap))⟩
  tokenG := { elemG := ElemG.ofEqLift 2 rfl }
  configG := ElemG.ofEq 3 rfl
  aliveG := { elemG := ElemG.ofEqLift 4 rfl }

section Ranks
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF]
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

/-! The specifications depend only on the standard axioms. -/

/--
info: 'Lantana.HeapLang.Examples.TicketLock.acquire_spec' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms acquire_spec

/--
info: 'Lantana.HeapLang.Examples.TicketLock.release_spec' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms release_spec

/--
info: 'Lantana.HeapLang.Examples.TicketLock.delete_spec' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms delete_spec

/--
info: 'Lantana.HeapLang.Examples.TicketLock.init_spec' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms init_spec

/--
info: 'Lantana.HeapLang.Examples.TicketLock.guar_isFairLockAlive' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms guar_isFairLockAlive

end

end LantanaTest.HeapLang.ExamplesTicketLock
