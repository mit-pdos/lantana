/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.Mask.Invariants
public import NoStepIndex.Model.Ghost.Saved
public import Lantana.HeapLang.Examples.TaskQueueClient

/-! # Higher-order storage, by ranks alone

Stratification with no knowledge. In a world with invariants and saved propositions, a body `P`
of rank `r` is stored natively, and its handle, of rank `Rank.succ r`, is stored in turn: in an
invariant (`inv_inv_alloc`, opened in two steps by `inv_inv_acc`) and as a saved proposition
(`saved_inv_alloc`, read back exactly by `saved_inv_acc`). Every rank is found by instance search.

A closed theorem about a program: the client of the task queue stores its tasks, judgments of
code, as floors at a rank (`Lantana/HeapLang/Examples/TaskQueueClient.lean`), and its liveness
and safety (`queue_liveness_safety`) reach no knowledge. -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.Storage

open Iris Iris.BI Iris.ProofMode Lantana
open NoStepIndex (GhostIn GNamed Over SavedF WithNative savedProp savedProp_alloc_native
  savedProp_agree)

universe u

section Storage

variable {GF : WorldSig.{u}} [InvGS GF] {P : IProp GF} {r : GF.I} [HasRank P r]
  {N N' : Namespace} {E : CoPset}

/-- The handle of an invariant of rank `r` has rank `Rank.succ r`, and the handle of an
invariant that holds it `Rank.succ (Rank.succ r)`. -/
example : HasRank (inv N' (inv N P)) (Rank.succ (Rank.succ r)) := inferInstance

/-- **An invariant holds the handle of an invariant.** From `P`, allocate `inv N P`, then the
invariant that holds that handle, one rank up. -/
theorem inv_inv_alloc : P ⊢ |={E}=> inv N' (inv N P) := by
  iintro HP
  imod inv_alloc N E P $$ HP with #H
  iapply inv_alloc N' E (inv N P) $$ H

/-- **Opening it in two steps**: the outer invariant gives the handle of the inner one, which
gives `P` itself. -/
theorem inv_inv_acc (hN : ↑N ⊆ E) (hN' : ↑N' ⊆ E) :
    inv N' (inv N P) ⊢ |={E, E \ ↑N}=> P ∗ (P ={E \ ↑N, E}=∗ True) := by
  iintro #H
  imod inv_acc hN' $$ H with ⟨#Hi, Hclose⟩
  imod Hclose $$ Hi with -
  iapply inv_acc hN $$ Hi

variable [GhostIn (GNamed (Over (WithNative GF.U) SavedF)) GF.F]

/-- **A saved proposition holds the handle of an invariant**, at the rank of that handle. -/
theorem saved_inv_alloc :
    P ⊢ |={E}=> ∃ γ,
      savedProp (WithNative.extend InvGS.interp) (Rank.succ r) γ (inv N P) := by
  iintro HP
  imod inv_alloc N E P $$ HP with -
  imod (savedProp_alloc_native (D := WithNative.extend InvGS.interp) (r := Rank.succ r)
    (P := inv N P)) with ⟨%γ, H⟩
  imodintro
  iexists γ
  iexact H

/-- **Reading it back**: a proposition `Q` saved under the same ghost name is the handle
itself, so `Q` opens the invariant. -/
theorem saved_inv_acc (γ : GName) (Q : IProp GF) (hN : ↑N ⊆ E) :
    savedProp (WithNative.extend InvGS.interp) (Rank.succ r) γ (inv N P) ∗
      savedProp (WithNative.extend InvGS.interp) (Rank.succ r) γ Q ∗
      Q ⊢ |={E, E \ ↑N}=> P ∗ (P ={E \ ↑N, E}=∗ True) := by
  iintro ⟨Hs, Hs', HQ⟩
  ihave %e := savedProp_agree $$ [Hs Hs']
  · iframe
  subst e
  iapply inv_acc hN $$ HQ

end Storage

/-! ## A closed theorem: the task queue's client -/

open Lantana.HeapLang Lantana.HeapLang.Examples
open scoped Lantana.TrProp

/-- **Liveness and safety of the reentrant queue client**, whose tasks are stored as floors of
their judgments at a rank: in every fair behaviour from the initial configuration, the main
thread returns `1`, a flag gets created that is `0` until it is `1` and then `1`, a task queue
gets created whose lock makes release progress, no thread is ever stuck, and once the main
thread has returned its value is `1`. -/
theorem queue_liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (TaskQueueClient.tp0, TaskQueueClient.σ0)) :
    (TaskQueueClient.rMain 0 τ ∧ TaskQueueClient.rQueue τ) ∧
      safetyIris 0 (fun _ v => v = Flag.v1) τ :=
  TaskQueueClient.liveness_safety τ hbeh hfair hpos hinit

/--
info: 'LantanaTest.Foundations.Storage.queue_liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms queue_liveness_safety

end LantanaTest.Foundations.Storage
