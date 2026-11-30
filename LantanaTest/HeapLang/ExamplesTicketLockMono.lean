/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests of the ticket lock with a monotone `next`: a world with its cameras (the class
`TicketLockMonoG` can be instantiated: the five cameras of `TicketLock` and the monotone
integers), the coercion of the ghost names, starvation freedom with no hypothesis about `next`,
and the axioms of the specifications. -/

namespace LantanaTest.HeapLang.ExamplesTicketLockMono

open Iris Iris.Std Lantana Lantana.HeapLang Lantana.HeapLang.Examples
  Lantana.HeapLang.Examples.TicketLockMono
open Lantana.HeapLang.Examples.TicketLock (TicketInfo TMap vLock)
open scoped Lantana.TrProp Lantana.TrSpec

noncomputable section

/-- The contractivity of a ghost variable's functor, as `GhostVarG` expects it. -/
abbrev ghostVarFContractive (A : Type) : RFunctorContractive (GhostVarF A) :=
  @instRFunctorContractiveProdOF _ _ OFunctor.constOF_RFunctorContractive
    instRFunctorContractiveAgreeRFOfOFunctorContractive

/-- A world with the cameras of the ticket lock (slots `0`–`4`) and the monotone integers
(slot `5`). -/
noncomputable def TLMGF : BundledGFunctors.{0} := fun n =>
  match n with
  | 0 => ⟨ULiftOF.{4} (constOFP (HeapView Int (Agree (DiscreteO TicketInfo)) TMap))⟩
  | 1 => { F := ULiftOF (constOF (HeapView Int (Agree (DiscreteO (Option OblId))) TMap))
           contractive := @ULiftOF.instRFunctorContractive _ OFunctor.constOF_RFunctorContractive }
  | 2 => { F := ULiftOF (GhostVarF Int)
           contractive := @ULiftOF.instRFunctorContractive _ (ghostVarFContractive Int) }
  | 3 => ⟨ULiftOF.{4} (constOFP (AuthMra (α := Layer) (· ≤ ·)))⟩
  | 4 => { F := ULiftOF (GhostVarF Unit)
           contractive := @ULiftOF.instRFunctorContractive _ (ghostVarFContractive Unit) }
  | 5 => ⟨ULiftOF MonoNatRF⟩
  | _ => ⟨constOFU Unit⟩

noncomputable instance : TicketLockMonoG TLMGF where
  ticketG := ⟨(ElemG.ofEq 0 (by unfold TLMGF; rfl) : ElemG TLMGF (ULiftOF.{4}
    (constOFP (HeapView Int (Agree (DiscreteO TicketInfo)) TMap)))).ofLift⟩
  oblG := ⟨@ElemG.ofEqLift TLMGF (constOF (HeapView Int (Agree (DiscreteO (Option OblId))) TMap))
    OFunctor.constOF_RFunctorContractive _ 1 (by unfold TLMGF; rfl)⟩
  tokenG := { elemG :=
    @ElemG.ofEqLift _ (GhostVarF Int) (ghostVarFContractive Int) _ 2 (by unfold TLMGF; rfl) }
  configG := (ElemG.ofEq 3 (by unfold TLMGF; rfl) : ElemG TLMGF (ULiftOF.{4}
    (constOFP (AuthMra (α := Layer) (· ≤ ·))))).ofLift
  aliveG := { elemG :=
    @ElemG.ofEqLift _ (GhostVarF Unit) (ghostVarFContractive Unit) _ 4 (by unfold TLMGF; rfl) }
  monoG := ⟨{ elem := ElemG.ofEqLift 5 (by unfold TLMGF; rfl), name := 0 }⟩

/-- The ghost names extend those of `TicketLock`, whose ghost state is reused through the
coercion. -/
example (γ : TicketLockMono.TicketLockName) : (γ : TicketLock.TicketLockName).γa = γ.γa := rfl

variable {GF : BundledGFunctors}

/-- A lock that cannot be deleted is starvation free, with no hypothesis about `next` (compare
`LantanaTest.HeapLang.ExamplesTicketLock`, where `next` is assumed monotone). -/
example (tl : Val) (τ : Trace (EventCfg Exp State Empty))
    (h : (aliveFairLockTrSpec (GF := GF) tl).external τ) :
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
