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

/-- `enqueue ql x` puts `x` at the end of the queue: its obligations `B`, children of `p`, move
into the worker's inbox, each paying one unit of fuel at the layer `ℓ.succ.succ`. -/
theorem enqueue_spec : ∃ μ : Measure, ∀ (G : S.Know) (i : ThreadId) (D : OblIds) (ql x : Val)
    (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → S.Code)
    {Φ : Val → OblIds → S.Know → S.iProp} [∀ v B, (φ v B).Means (Φ v B)] (p : Parent)
    (K B : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 1 μ) ∗ thKids i D ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
        ([∗set] b ∈ B, Obl.fuel b ℓ.succ.succ 1) ∗ Φ x B G ∗ isQueue ql γ ℓ φ }}
      hl(v(&enqueue) v(&ql) v(&x)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ thKids i D ∗ Par.kids p (K \ B) }} := by
  obtain ⟨μa, hacq⟩ := TicketLock.acquire_spec (S := S)
  obtain ⟨μr, hrel⟩ := TicketLock.release_spec (S := S)
  refine ⟨6 + μa + (21 + μr), fun G i D ql x γ ℓ φ Φ _ p K B => ?_⟩
  rw [Ordinal.one_eq_succ_zero]
  lwp_start
  iintro ⟨HD, Fs, HKi, HK, %hBK, HFB, Hφ, #IQ⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fsr⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨HF, Fsa⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  imod Obl.fuel_layer_mono_set D (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fsr with Fsr
  unfold isQueue
  icases IQ with ⟨%lhptr, %ltptr, %tl, %hql, #I, #AL, #CF, #IFLA⟩
  subst hql
  ihave #IFL := TicketLock.isFairLockAliveWith_isFairLockWith _ _ _ _ $$ IFLA
  unfold enqueue
  lwp_pures
  lwp_apply hacq (21 + μr) i D tl γ.tl .discard .discard 0 (queueLock φ γ.γq lhptr ltptr) G $$
    [$HD $Fsa $HKi $AL $CF $IFL] with %κu ⟨HT, %hκu, HD, HKi, Kk, Fk, -, -, Tk, HR⟩
  ihave Fs := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 (21 + μr)) hκu).2 $$ [Fk Fsr]
  · iframe Fk Fsr
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨HF, Fsr⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  icases HR with ⟨%lh, %lt, %vs, Plh, Plt, Q, QC⟩
  lwp_pures
  lwp_load
  lwp_pures
  lwp_alloc newt with Pnewt
  lwp_pures
  icases contents_enqueue φ vs lh lt G $$ QC with ⟨Plt', QC⟩
  lwp_store
  ihave QC := QC $$ %x %B %newt Plt' Hφ Pnewt
  lwp_pures
  lwp_store
  lwp_pures
  imod queueInv_enqueue (G := G) (E := ⊤) ℓ γ.γq γ.γd vs x p K B hBK $$ I Q HK HFB with ⟨Q, HK⟩
  lwp_apply hrel i (D.insert κu) (.thread i) (D.insert κu) tl γ.tl .discard κu
      (queueLock φ γ.γq lhptr ltptr) G $$ [$HD $Fsr $HKi $Kk $Tk $AL $IFL Plh Plt Q QC] with
    ⟨HT, HD, HKi, -⟩
  · isplitr
    · ipureintro
      exact OblIds.mem_insert.2 (.inl rfl)
    iexists lh, newt, vs ++ [(x, B)]
    iframe Plh Plt Q QC
  have hD : ∀ z, z ∈ (D.insert κu).erase κu ↔ z ∈ D := fun z => by
    rw [OblIds.mem_erase, OblIds.mem_insert]
    exact ⟨fun ⟨hz, hz'⟩ => hz'.resolve_left hz, fun hz => ⟨fun h => hκu (h ▸ hz), .inr hz⟩⟩
  iapply HΦ
  ihave HD := Th.carriers_congr hD $$ HD
  ihave HKi := Par.kids_congr hD $$ HKi
  iframe HT HD HKi HK

end Specs

end Lantana.HeapLang.Queue

end
