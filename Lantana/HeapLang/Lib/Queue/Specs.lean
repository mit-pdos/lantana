/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Queue.Invariant
public import Lantana.HeapLang.Lib.TicketLock

/-! # The queue: specifications

The specifications of `init`, `enqueue` and `dequeue`, each applying the lock's. `init` makes the
queue before its family of codes is chosen: the family is given to the update of its
postcondition, so that it may mention the queue. The invariant is installed by
`isQueue_initialize` once the worker's inbox exists. Enqueuing moves the obligations of the
element from their parent into the inbox; dequeuing moves them into a new container below the
thread. The fuel of `enqueue` and `dequeue` is at the layer `1`, above the lock's level `0`, as
`acquire` asks. A specification that takes or gives an element states it at what the family
means, at the knowledge of the triple.

## Main statements
`init_spec`, `enqueue_spec`, `dequeue_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Queue
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock (TicketInfo IntMap isFairLockAlive)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

section Specs
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- `init` makes a queue `ql` whose family of codes `φ` is chosen after, so that it may mention
`ql` and `γ`; the steps are paid by the bill `D` of the thread with the fuel `μ` of each of its
obligations. -/
theorem init_spec : ∃ μ : Measure, ∀ (G : S.Know) (i : ThreadId) (D : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) }}
      hl(v(&init) #()) @ G ; i ; ⊤
    l{{ (ql : Val) (γ : QueueName), RET ql; thCarriers i D ∗
        ∀ φ : Val → OblIds → S.Code, |={⊤}=>m[G] isQueueInit ql γ φ }} := by
  obtain ⟨μi, hi⟩ := TicketLock.init_spec (S := S)
  refine ⟨10 + μi, fun G i D => ?_⟩
  lwp_start
  iintro ⟨HD, HF⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Fi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold init
  lwp_pures
  lwp_alloc node with Hnode
  lwp_pures
  lwp_apply hi 0 i D G $$ [$HD $Fi] with %tl %γl ⟨HT, HD, AL, CF, Hmk⟩
  lwp_alloc ltptr with Hlt
  lwp_alloc lhptr with Hlh
  lwp_pures
  lwp_value
  imod ghostVar_alloc_halves ([] : List (Val × OblIds)) with ⟨%γq, Q, Q0⟩
  imod ghostVar_alloc (0 : OblId) with ⟨%γd, Gd⟩
  imod ghostVar_persist $$ AL with #AL
  imod lockLevel_persist $$ CF with #CF
  imodintro
  iapply HΦ $$ %(vQueue lhptr ltptr tl) %⟨γl, γq, γd⟩
  iframe HT HD
  iintro %φ
  imod Hmk $$ %⊤ %(queueLock φ γq lhptr ltptr) [Hlh Hlt Hnode Q0] with #IFL
  · rw [Code.Means.pred_eq]
    iexists node, node, []
    iframe Hlh Hlt Q0
    iapply (contents_nil φ node node G).2
    iframe Hnode
    ipureintro
    rfl
  imod TicketLock.isFairLock_register_alive tl γl _ $$ IFL AL with #IFLA
  imodintro
  unfold isQueueInit
  iexists lhptr, ltptr, tl
  iframe Q Gd AL CF IFLA
  ipureintro
  rfl

end Specs

end Lantana.HeapLang.Queue

end
