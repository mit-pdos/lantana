/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana
public import Lantana.HeapLang.Examples.TicketLock2
public import Lantana.HeapLang.Examples.TicketLock2Client
public import Lantana.HeapLang.Examples.TicketLock2IfaceClient
public import Lantana.HeapLang.Examples.TicketLock2IfaceContended

/-! Tests of the starvation-free ticket lock (`TicketLock2`) and its client (`TicketLock2Client`):
the programs, the world, the ranks of the lock at a protected resource of any rank, the trace
properties, the end-to-end corollaries and their axioms, and those of the two clients against
the lock's interface (`TicketLock2IfaceClient`, `TicketLock2IfaceContended`). -/

namespace LantanaTest.HeapLang.ExamplesTicketLock2

open Lantana Lantana.HeapLang Lantana.HeapLang.Examples
open scoped Lantana.TrProp

/-- `release` increments the ticket being served. -/
example : TicketLock2.release = hl_val(λ lnc, let curr := snd(lnc); curr ← !curr + #1) := rfl

/-- The client acquires and releases a new lock, and returns `42`. -/
example : TicketLock2Client.main = hl_val(λ _,
    let l := v(&TicketLock2.init) #();
    v(&TicketLock2.acquire) l;
    v(&TicketLock2.release) l;
    #42) := rfl

/-- The world has the cameras of the lock. -/
noncomputable example : TicketLock2.TicketLock2G ExGF := inferInstance

section Ranks
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [HeapGS GF.I GF.G]
  [TicketLock2.TicketLock2G GF]
  [FairChoices Idx]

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

/-- Starvation freedom of a lock, from its guarantee. -/
example (tl : Val) : TicketLock2.fairLockTrSpec tl ⊆ TicketLock2.fairLockStarvationFree tl :=
  TicketLock2.fairLock_starvationFree tl

/-- The end-to-end statement of `TicketLock2Client`, liveness and safety. -/
example (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (TicketLock2Client.tp0, TicketLock2Client.σ0)) :
    (◇ₜ TrProp.state (ThreadExprSat 0 [] (.val TicketLock2Client.v42)) ∧ₜ
      ◇ₜ (∃ₜ (next : Loc) (curr : Loc), TicketLock2.starvationFree next curr)) τ ∧
      safetyIris 0 (fun _ v => v = TicketLock2Client.v42) τ :=
  TicketLock2Client.ticketLockClient_liveness_safety τ hbeh hfair hpos hinit

/-! The specifications and the end-to-end corollaries depend only on the standard axioms. -/

/--
info: 'Lantana.HeapLang.Examples.TicketLock2.acquire_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TicketLock2.acquire_spec

/--
info: 'Lantana.HeapLang.Examples.TicketLock2.release_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TicketLock2.release_spec

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Client.ticketLockClient_liveness_safety' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TicketLock2Client.ticketLockClient_liveness_safety

/--
info: 'Lantana.HeapLang.Examples.TicketLock2IfaceClient.ticketLockClient_liveness_safety' depends
 on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TicketLock2IfaceClient.ticketLockClient_liveness_safety

/--
info: 'Lantana.HeapLang.Examples.TicketLock2IfaceContended.contendedClient_liveness_safety'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TicketLock2IfaceContended.contendedClient_liveness_safety

end LantanaTest.HeapLang.ExamplesTicketLock2
