/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Queue
public import Lantana.Budget.HeapLang.Lib.TicketLock

/-! # The queue, paid by units

The specifications of `Lantana.HeapLang.Queue` with a unit of a depth in place of fuel of a
measure. Each function has a depth (`initDepth`, `enqueueDepth`, `dequeueDepth`), and a call is
paid by one unit of it for each obligation of the bill of the thread, in fuel of a layer `L`;
`enqueue` and `dequeue` take their units above the lock's level `0`, as the lock's `acquire` asks.
The lock is taken and released by `TicketLock.Budgeted.acquire_spec` and `release_spec`: the unlock
obligation carries a unit of the depth of the caller, whose gas pays its part of the rest of the
body. The obligations of an enqueued element each carry a seed at the layer `ℓ.succ.succ`. The
fresh containers that `dequeue` makes, for a dequeued element and for the worker's new inbox, are
made with the gas of their part of the rest of the body and give the caller a unit of a depth it
chooses (`dequeueRes`). The programs, the ghost state, the invariant and its three changes, the
handles, the guarantees and the properties of the runs are the queue's.

## Main statements
`initDepth`, `enqueueDepth`, `dequeueDepth`, `dequeueRes`, `dequeueRes_cases`, `init_spec`,
`enqueue_spec`, `dequeue_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Queue.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock (TicketInfo IntMap)
open scoped Lantana.Sig

/-! ## The depths -/

/-- The depth of `init`, which calls the lock's `init`. -/
abbrev initDepth : Depth := Depth.above [TicketLock.Budgeted.initDepth]

/-- The depth of `enqueue`, which calls the lock's `acquire` and `release`. -/
abbrev enqueueDepth : Depth :=
  Depth.above [TicketLock.Budgeted.acquireDepth, TicketLock.Budgeted.releaseDepth]

/-- The depth of `dequeue`, which calls the lock's `acquire` and `release`. -/
abbrev dequeueDepth : Depth :=
  Depth.above [TicketLock.Budgeted.acquireDepth, TicketLock.Budgeted.releaseDepth]

/-! ## What `dequeue` gives back -/

section Dequeue
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]

/-- What `dequeue` gives back, by the shape of its result, when the elements are `P` at the
caller's knowledge: `Queue.dequeueRes` with a unit of the depth `d` in each fresh container. The
worker (`b = true`) gets a fresh inbox `ng` and gives back its old inbox `wg`, now without
children; a dequeued element comes with a fresh container `g` of its obligations, a child of the
thread. -/
def dequeueRes (d : Depth) (b : Bool) (wg : OblId) (i : ThreadId) (D : OblIds)
    (P : Val → OblIds → S.iProp) (γ : QueueName) (ℓ : Layer) : Val → S.iProp
  | .injL (.lit .unit) =>
    if b then iprop(∃ ng : OblId, thKids i (D.insert ng) ∗ thCarriers i (D.insert ng) ∗
      ⌜ng ∉ D⌝ ∗ worker γ ng ∗ oblKids wg ∅ ∗ Obl.assigned wg 1 ∗ Budget.unit {ng} ℓ d)
    else iprop(thKids i D ∗ thCarriers i D)
  | .injR v => iprop(∃ (g : OblId) (B : OblIds), P v B ∗ oblKids g B ∗ Obl.assigned g 1 ∗
      Budget.unit {g} ℓ d ∗ ⌜g ∉ D⌝ ∗
      if b then iprop(∃ ng : OblId, thKids i ((D.insert g).insert ng) ∗
        thCarriers i ((D.insert g).insert ng) ∗ ⌜ng ∉ D ∧ g ≠ ng⌝ ∗
        worker γ ng ∗ oblKids wg ∅ ∗ Obl.assigned wg 1 ∗ Budget.unit {ng} ℓ d)
      else iprop(thKids i (D.insert g) ∗ thCarriers i (D.insert g)))
  | _ => iprop(False)

/-- The result of `dequeue` is `none` or `some v`. -/
theorem dequeueRes_cases (d : Depth) (b : Bool) (wg : OblId) (i : ThreadId) (D : OblIds)
    (P : Val → OblIds → S.iProp) (γ : QueueName) (ℓ : Layer) (x : Val) :
    dequeueRes d b wg i D P γ ℓ x ⊢ ⌜x = vNone ∨ ∃ v, x = .injR v⌝ := by
  match x with
  | .injL (.lit .unit) => exact pure_intro (.inl rfl)
  | .injR v => exact pure_intro (.inr ⟨v, rfl⟩)
  | .lit _ | .rec_ _ _ _ | .pair _ _ | .injL (.lit (.int _)) | .injL (.lit (.bool _))
  | .injL (.lit .poison) | .injL (.lit (.loc _)) | .injL (.rec_ _ _ _) | .injL (.pair _ _)
  | .injL (.injL _) | .injL (.injR _) => exact false_elim

end Dequeue

/-! ## The specifications -/

section Specs
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- `init` makes a queue `ql` whose family of codes `φ` is chosen after, so that it may mention
`ql` and `γ`, at a mask that holds the lock's invariant. The call is paid by a unit of `initDepth`
for each obligation of the bill `D` of the thread, in fuel of any layer `L`. -/
theorem init_spec (L : Layer) (G : S.Know) (i : ThreadId) (D : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L initDepth }}
      hl(v(&init) #()) @ G ; i ; ⊤
    l{{ (ql : Val) (γ : QueueName), RET ql; thCarriers i D ∗
        ∀ (E : NSet Name) (φ : Val → OblIds → S.Code), ⌜↑TicketLock.invN ⊆ E⌝ -∗
          |={E}=>m[G] isQueueInit ql γ φ }} := by
  lwp_start
  iintro ⟨HD, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold init
  gas_pures
  gas_fuel HF
  lwp_alloc node with Hnode
  gas_pures
  gas_unit HB : TicketLock.Budgeted.initDepth
  lwp_apply TicketLock.Budgeted.init_spec L 0 i D G $$ [$HD $HB] with
    %tl %γl ⟨HT, HD, AL, CF, Hmk⟩
  gas_fuel HF
  lwp_alloc ltptr with Hlt
  gas_fuel HF
  lwp_alloc lhptr with Hlh
  gas_pures
  lwp_value
  imod ghostVar_alloc_halves ([] : List (Val × OblIds)) with ⟨%γq, Q, Q0⟩
  imod ghostVar_alloc (0 : OblId) with ⟨%γd, Gd⟩
  imod ghostVar_persist $$ AL with #AL
  imod lockLevel_persist $$ CF with #CF
  imodintro
  iapply HΦ $$ %(vQueue lhptr ltptr tl) %⟨γl, γq, γd⟩
  iframe HT HD
  iintro %E %φ %hE
  imod Hmk $$ %E %(queueLock φ γq lhptr ltptr) [Hlh Hlt Hnode Q0] with #IFL
  · rw [Code.Means.pred_eq]
    iexists node, node, []
    iframe Hlh Hlt Q0
    iapply (contents_nil φ node node G).2
    iframe Hnode
    ipureintro
    rfl
  imod TicketLock.isFairLock_register_alive (E := E) tl γl _ hE $$ IFL AL with #IFLA
  imodintro
  unfold isQueueInit
  iexists lhptr, ltptr, tl
  iframe Q Gd AL CF IFLA
  ipureintro
  rfl

/-- `enqueue ql x` puts `x` at the end of the queue: its obligations `B`, children of `p`, move
into the worker's inbox, each paying a seed at the layer `ℓ.succ.succ`. The call is paid by a unit
of `enqueueDepth` for each obligation of the bill `D` of the thread, in fuel of a layer `L` above
the lock's level `0`. -/
theorem enqueue_spec (L : Layer) (h : 0 < L) (G : S.Know) (i : ThreadId) (D : OblIds)
    (ql x : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → S.Code)
    {Φ : Val → OblIds → S.Know → S.iProp} [∀ v B, (φ v B).Means (Φ v B)] (p : Parent)
    (K B : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L enqueueDepth ∗ thKids i D ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
        Budget.seed B ℓ.succ.succ ∗ Φ x B G ∗ isQueue ql γ ℓ φ }}
      hl(v(&enqueue) v(&ql) v(&x)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ thKids i D ∗ Par.kids p (K \ B) }} := by
  lwp_start
  iintro ⟨HD, HB, HKi, HK, %hBK, HFB, Hφ, #IQ⟩ HΦ
  imod Budget.enter $$ HB with HGas
  ihave HFB := (Budget.seed_fuel ℓ.succ.succ).1 $$ HFB
  unfold isQueue
  icases IQ with ⟨%lhptr, %ltptr, %tl, %hql, #I, #AL, #CF, #IFLA⟩
  subst hql
  ihave #IFL := TicketLock.isFairLockAliveWith_isFairLockWith _ _ _ _ $$ IFLA
  unfold enqueue
  gas_pures
  gas_unit HB : TicketLock.Budgeted.acquireDepth
  lwp_apply TicketLock.Budgeted.acquire_spec L enqueueDepth i D tl γ.tl .discard .discard 0 h
      (queueLock φ γ.γq lhptr ltptr) G $$ [$HD $HB $HKi $AL $CF $IFL] with
    %κu ⟨HT, %hκu, HD, HKi, Kk, HBk, -, -, Tk, HR⟩
  imod Budget.enter $$ HBk with HGk
  icases HR with ⟨%lh, %lt, %vs, Plh, Plt, Q, QC⟩
  gas_pures
  gas_fuel HF
  lwp_load
  gas_pures
  gas_fuel HF
  lwp_alloc newt with Pnewt
  gas_pures
  icases contents_enqueue φ vs lh lt G $$ QC with ⟨Plt', QC⟩
  gas_fuel HF
  lwp_store
  ihave QC := QC $$ %x %B %newt Plt' Hφ Pnewt
  gas_pures
  gas_fuel HF
  lwp_store
  gas_pures
  imod queueInv_enqueue (G := G) (E := ⊤) ℓ γ.γq γ.γd vs x p K B hBK $$ I Q HK HFB with ⟨Q, HK⟩
  gas_unit HB : TicketLock.Budgeted.releaseDepth at 0
  lwp_apply TicketLock.Budgeted.release_spec 0 i (D.insert κu) (.thread i) (D.insert κu) tl γ.tl
      .discard κu (queueLock φ γ.γq lhptr ltptr) G $$
      [$HD $HB $HKi $Kk $Tk $AL $IFL Plh Plt Q QC] with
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

/-- `dequeue ql` takes out the first element, if any. The worker (`b = true`, with its inbox `wg`)
gets a fresh inbox `ng`, into which the obligations of the other elements move, and gets back
`wg` without children; the obligations `B` of a dequeued element move into a fresh container `g`,
a child of the thread. Both carry a unit of the depth `d` that the caller chooses. The call is
paid by a unit of `dequeueDepth` for each obligation of the bill `D` of the thread, in fuel of a
layer `L` above the lock's level `0`. -/
theorem dequeue_spec (L : Layer) (h : 0 < L) (G : S.Know) (i : ThreadId) (D : OblIds) (ql : Val)
    (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → S.Code)
    {Φ : Val → OblIds → S.Know → S.iProp} [∀ v B, (φ v B).Means (Φ v B)] (d : Depth)
    (b : Bool) (wg : OblId) :
    l{{ thCarriers i D ∗ Budget.unit D L dequeueDepth ∗ thKids i D ∗
        (if b then worker γ wg else emp) ∗ isQueue ql γ ℓ φ }}
      hl(v(&dequeue) v(&ql)) @ G ; i ; ⊤
    l{{ (x : Val), RET x; dequeueRes d b wg i D (fun v B => Φ v B G) γ ℓ x }} := by
  lwp_start
  iintro ⟨HD, HB, HKi, HW, #IQ⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold isQueue
  icases IQ with ⟨%lhptr, %ltptr, %tl, %hql, #I, #AL, #CF, #IFLA⟩
  subst hql
  ihave #IFL := TicketLock.isFairLockAliveWith_isFairLockWith _ _ _ _ $$ IFLA
  unfold dequeue
  gas_pures
  gas_unit HB : TicketLock.Budgeted.acquireDepth
  lwp_apply TicketLock.Budgeted.acquire_spec L dequeueDepth i D tl γ.tl .discard .discard 0 h
      (queueLock φ γ.γq lhptr ltptr) G $$ [$HD $HB $HKi $AL $CF $IFL] with
    %κu ⟨HT, %hκu, HD, HKi, Kk, HBk, -, -, Tk, HR⟩
  imod Budget.enter $$ HBk with HGk
  icases HR with ⟨%lh, %lt, %vs, Plh, Plt, Q, QC⟩
  gas_pures
  gas_fuel HF
  lwp_load
  gas_pures
  cases vs with
  | nil =>
    icases (contents_nil φ lh lt G).1 $$ QC with ⟨%hlt, Pl⟩
    subst hlt
    gas_fuel HF
    lwp_load
    gas_pures
    cases b with
    | false =>
      gas_unit HB : TicketLock.Budgeted.releaseDepth at 0
      lwp_apply TicketLock.Budgeted.release_spec 0 i (D.insert κu) (.thread i) (D.insert κu) tl
          γ.tl .discard κu (queueLock φ γ.γq lhptr ltptr) G $$
          [$HD $HB $HKi $Kk $Tk $AL $IFL Plh Plt Q Pl] with
        ⟨HT, HD, HKi, -⟩
      · isplitr
        · ipureintro
          exact OblIds.mem_insert.2 (.inl rfl)
        iexists lh, lh, []
        iframe Plh Plt Q
        iapply (contents_nil φ lh lh G).2
        iframe Pl
        ipureintro
        rfl
      have hD : ∀ z, z ∈ (D.insert κu).erase κu ↔ z ∈ D := fun z => by
        simp only [OblIds.mem_erase, OblIds.mem_insert]
        grind
      ihave HD := Th.carriers_congr hD $$ HD
      ihave HKi := Par.kids_congr hD $$ HKi
      gas_pures
      lwp_value
      imodintro
      iapply HΦ
      iframe HT
      simp only [dequeueRes, Bool.false_eq_true, ↓reduceIte]
      iframe HKi HD
    | true =>
      simp only [↓reduceIte]
      unfold worker
      icases HW with ⟨Gw, Aw⟩
      -- The new inbox joins the bill: the caller's unit, and a unit of `dequeueDepth` whose gas
      -- pays its part of the rest of the body.
      imod queueInv_renew (G := G) (E := ⊤) ℓ γ.γq γ.γd [] wg i (D.insert κu)
          (d.unit + dequeueDepth.unit) $$ I Q Gw HKi HD [] with
        ⟨%ng, %hng, HKi, HD, Kw, Gw, Ang, Fng, Q⟩
      · rw [List.map_nil]
        iapply BigSepL.bigSepL_nil.2
      icases (Obl.fuel_add ng ℓ _ _).1 $$ Fng with ⟨Fng, HBng⟩
      ihave Fng := (Budget.unit_singleton ng d).2 $$ Fng
      ihave HBng := (Budget.unit_singleton ng dequeueDepth).2 $$ HBng
      imod Budget.enter $$ HBng with HGng
      gas_unit HB : TicketLock.Budgeted.releaseDepth at 0
      lwp_apply TicketLock.Budgeted.release_spec 0 i ((D.insert κu).insert ng) (.thread i)
          ((D.insert κu).insert ng) tl γ.tl .discard κu (queueLock φ γ.γq lhptr ltptr) G $$
          [$HD $HB $HKi $Kk $Tk $AL $IFL Plh Plt Q Pl] with
        ⟨HT, HD, HKi, -⟩
      · isplitr
        · ipureintro
          exact OblIds.mem_insert.2 (.inr (OblIds.mem_insert.2 (.inl rfl)))
        iexists lh, lh, []
        iframe Plh Plt Q
        iapply (contents_nil φ lh lh G).2
        iframe Pl
        ipureintro
        rfl
      simp only [OblIds.mem_insert, not_or] at hng
      have hD : ∀ z, z ∈ ((D.insert κu).insert ng).erase κu ↔ z ∈ D.insert ng := fun z => by
        simp only [OblIds.mem_erase, OblIds.mem_insert]
        grind
      ihave HD := Th.carriers_congr hD $$ HD
      ihave HKi := Par.kids_congr hD $$ HKi
      gas_pures
      lwp_value
      imodintro
      iapply HΦ
      iframe HT
      simp only [dequeueRes, ↓reduceIte]
      iexists ng
      unfold worker
      iframe HKi HD Gw Ang Kw Aw Fng
      ipureintro
      exact hng.2
  | cons a vs =>
    obtain ⟨v, B⟩ := a
    icases (contents_cons φ v B vs lh lt G).1 $$ QC with ⟨%l, Pl, Hφ, QC⟩
    gas_fuel HF
    lwp_load
    gas_pures
    gas_fuel HF
    lwp_store
    gas_pures
    gas_fuel HF
    lwp_free
    gas_pures
    imod queueInv_dequeue (G := G) (E := ⊤) ℓ γ.γq γ.γd v B vs i (D.insert κu)
        (d.unit + dequeueDepth.unit) $$ I Q HKi HD with
      ⟨%g, %hg, HKi, HD, Kg, Ag, Fg, Q, F1⟩
    icases (Obl.fuel_add g ℓ _ _).1 $$ Fg with ⟨Fg, HBg⟩
    ihave Fg := (Budget.unit_singleton g d).2 $$ Fg
    ihave HBg := (Budget.unit_singleton g dequeueDepth).2 $$ HBg
    imod Budget.enter $$ HBg with HGg
    cases b with
    | false =>
      gas_unit HB : TicketLock.Budgeted.releaseDepth at 0
      lwp_apply TicketLock.Budgeted.release_spec 0 i ((D.insert κu).insert g) (.thread i)
          ((D.insert κu).insert g) tl γ.tl .discard κu (queueLock φ γ.γq lhptr ltptr) G $$
          [$HD $HB $HKi $Kk $Tk $AL $IFL Plh Plt Q QC] with
        ⟨HT, HD, HKi, -⟩
      · isplitr
        · ipureintro
          exact OblIds.mem_insert.2 (.inr (OblIds.mem_insert.2 (.inl rfl)))
        iexists l, lt, vs
        iframe Plh Plt Q QC
      simp only [OblIds.mem_insert, not_or] at hg
      have hD : ∀ z, z ∈ ((D.insert κu).insert g).erase κu ↔ z ∈ D.insert g := fun z => by
        simp only [OblIds.mem_erase, OblIds.mem_insert]
        grind
      ihave HD := Th.carriers_congr hD $$ HD
      ihave HKi := Par.kids_congr hD $$ HKi
      gas_pures
      lwp_value
      imodintro
      iapply HΦ
      iframe HT
      simp only [dequeueRes, Bool.false_eq_true, ↓reduceIte]
      iexists g, B
      iframe Hφ Kg Ag Fg HKi HD
      ipureintro
      exact hg.2
    | true =>
      simp only [↓reduceIte]
      unfold worker
      icases HW with ⟨Gw, Aw⟩
      imod queueInv_renew (G := G) (E := ⊤) ℓ γ.γq γ.γd vs wg i ((D.insert κu).insert g)
          (d.unit + dequeueDepth.unit) $$ I Q Gw HKi HD F1 with
        ⟨%ng, %hng, HKi, HD, Kw, Gw, Ang, Fng, Q⟩
      icases (Obl.fuel_add ng ℓ _ _).1 $$ Fng with ⟨Fng, HBng⟩
      ihave Fng := (Budget.unit_singleton ng d).2 $$ Fng
      ihave HBng := (Budget.unit_singleton ng dequeueDepth).2 $$ HBng
      imod Budget.enter $$ HBng with HGng
      gas_unit HB : TicketLock.Budgeted.releaseDepth at 0
      lwp_apply TicketLock.Budgeted.release_spec 0 i (((D.insert κu).insert g).insert ng)
          (.thread i) (((D.insert κu).insert g).insert ng) tl γ.tl .discard κu
          (queueLock φ γ.γq lhptr ltptr) G $$
          [$HD $HB $HKi $Kk $Tk $AL $IFL Plh Plt Q QC] with
        ⟨HT, HD, HKi, -⟩
      · isplitr
        · ipureintro
          simp only [OblIds.mem_insert, true_or, or_true]
        iexists l, lt, vs
        iframe Plh Plt Q QC
      simp only [OblIds.mem_insert, not_or] at hg hng
      have hD : ∀ z, z ∈ (((D.insert κu).insert g).insert ng).erase κu ↔
          z ∈ (D.insert g).insert ng := fun z => by
        simp only [OblIds.mem_erase, OblIds.mem_insert]
        grind
      ihave HD := Th.carriers_congr hD $$ HD
      ihave HKi := Par.kids_congr hD $$ HKi
      gas_pures
      lwp_value
      imodintro
      iapply HΦ
      iframe HT
      simp only [dequeueRes, ↓reduceIte]
      iexists g, B
      iframe Hφ Kg Ag Fg
      isplitr
      · ipureintro
        exact hg.2
      iexists ng
      unfold worker
      iframe HKi HD Gw Ang Kw Aw Fng
      ipureintro
      exact ⟨hng.2.2, fun h => hng.1 h.symm⟩

end Specs

end Lantana.HeapLang.Queue.Budgeted

end
