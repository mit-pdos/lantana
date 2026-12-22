/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Lib.Queue
public import Lantana.HeapLang.Sig.Standard

/-! # Tests of the queue paid by units

* at a variable signature that has the library's seven resources, a client with a depth of its
  own above those of `init`, `enqueue` and `dequeue`, whose calls are paid by `gas_unit` and
  applied by `lwp_apply` from `Queue.Budgeted.init_spec`, `enqueue_spec` and `dequeue_spec`: it
  makes a queue, installs its invariant with a fresh inbox whose gas joins the thread's, enqueues
  an element with one obligation and its seed, and dequeues as the worker; the fresh containers
  carry a unit of a depth that the caller of the client chooses;
* the library closed: a signature that gives the seven resources, and the client at it.

The programs, the codes and the guarantees of the handles and the properties of the runs are the
queue's, tested with it. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.HeapLang.Lib.Queue
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Queue
open Lantana.HeapLang.TicketLock (TicketInfo IntMap)
open Ordinals (Ordinal)
open scoped Lantana.Sig

/-! ## A client -/

/-- A client that makes a queue, puts `#1` in it and takes an element out. -/
def client : Val :=
  hl_val(λ _, let q := v(&Queue.init) #(); v(&enqueue) q #1; v(&dequeue) q)

/-- The depth of `client`, above those of `init`, `enqueue` and `dequeue`. -/
abbrev clientDepth : Depth :=
  Depth.above [Budgeted.initDepth, Budgeted.enqueueDepth, Budgeted.dequeueDepth]

section Client
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The client, from `Queue.Budgeted.init_spec`, `enqueue_spec` and `dequeue_spec`, paid by a
unit of its depth at a layer `L` from `1` up: the elements are `#1`; the inbox `g` is made after
the queue at a layer `ℓ` from `1` up, with the gas of the client's body, and is the worker's; the
obligation `k` of the element leaves its parent `p` with its seed; the calls of `enqueue` and
`dequeue` are paid at the layer `1`, and the fresh containers carry a unit of the depth `d`. -/
theorem client_spec (L : Layer) (h : 1 ≤ L) (G : S.Know) (i : ThreadId) (D : OblIds) (ℓ : Layer)
    (hℓ : 1 ≤ ℓ) (d : Depth) (p : Parent) (K : OblIds) (k : OblId) :
    l{{ thCarriers i D ∗ Budget.unit D L clientDepth ∗ thKids i D ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        Budget.seed {k} ℓ.succ.succ }}
      hl(v(&client) #()) @ G ; i ; ⊤
    l{{ (x : Val), RET x; Par.kids p (K \ {k}) ∗ ∃ (γ : QueueName) (g : OblId), ⌜g ∉ D⌝ ∗
        Budgeted.dequeueRes d true g i (D.insert g) (fun v _ => iprop(⌜v = hl_val(#1)⌝)) γ ℓ
          x }} := by
  lwp_start
  iintro ⟨HD, HB, HKi, HK, %hk, Fk⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold client
  gas_pures
  gas_unit HB : Budgeted.initDepth
  lwp_apply Budgeted.init_spec L G i D $$ [$HD $HB] with %ql %γ ⟨HT, HD, Hmk⟩
  imod Hmk $$ %⊤ %(fun v _ => code(⌜v = hl_val(#1)⌝)) [] with Hq
  · ipureintro
    solve_ndisj
  imod Budget.new_gas ⊤ (.thread i) D D ℓ
      (Depth.inner [Budgeted.initDepth, Budgeted.enqueueDepth, Budgeted.dequeueDepth]) $$
      [] HKi HD with ⟨%g, %hg, HKi, HD, Kg, Ag, -, HGg, #Wg⟩
  · iapply Par.le_thread
  imod isQueue_initialize ql γ ℓ _ g $$ Hq Kg Wg Ag with ⟨#Hq, Hw⟩
  gas_pures
  gas_unit HB : Budgeted.enqueueDepth at 1
  lwp_apply Budgeted.enqueue_spec 1 (by layer_lt) G i (D.insert g) ql hl_val(#1) γ ℓ _ p K {k} $$
      [$HD $HB $HKi $HK $Fk $Hq] with ⟨HT, HD, HKi, HK⟩
  · isplitr
    · ipureintro
      exact fun z hz => (LawfulSet.mem_singleton.1 hz) ▸ hk
    ipureintro
    trivial
  gas_pures
  gas_unit HB : Budgeted.dequeueDepth at 1
  lwp_apply Budgeted.dequeue_spec 1 (by layer_lt) G i (D.insert g) ql γ ℓ _ d true g $$
      [$HD $HB $HKi $Hq Hw] with %x ⟨HT, Hx⟩
  · iexact Hw
  iapply HΦ
  iframe HT HK
  iexists γ, g
  iframe Hx
  ipureintro
  exact hg

end Client

/-! ## The library closed -/

/-- The signature of the queue: the lock's five resources and the two ghost variables. -/
abbrev queueSig : Sig :=
  heapSig (ExtRes := GenMap (GhostMapR Int (Option OblId) IntMap) × GenMap (GhostVarR Int) ×
      GenMap (GhostVarR Unit) × GenMap (GhostVarR (List (Val × OblIds))) ×
      GenMap (GhostVarR OblId))
    (ExtRes₁ := GenMap (GhostMapR Int TicketInfo IntMap) × GenMap LockLevelR)

/-- The client at the closed signature: an instance of its specification. -/
example := client_spec (S := queueSig)

end LantanaTest.Budget.HeapLang.Lib.Queue

end
