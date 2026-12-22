/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Queue
public import Lantana.HeapLang.Sig.Standard

/-! # Tests of the queue

* the programs `init`, `enqueue` and `dequeue`, and the shape of the queue;
* at a variable signature that has the library's seven resources: a client that makes a queue,
  installs its invariant with a fresh inbox, enqueues an element with one obligation and
  dequeues as the worker, from the three specifications; the codes of handles over families
  that name another queue or have the shape of tasks; the guarantee of the handle, and that of
  a formula that holds two handles, inferred;
* the library closed: a signature that gives the seven resources, and the client at it;
* release progress and starvation freedom, from the queue's guarantee. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Lib.Queue
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Queue
open Lantana.HeapLang.TicketLock (TicketInfo IntMap vLock releaseProgress nextMonotone
  starvationFree releaseProgress_starvationFree)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp Lantana.Measure

/-! ## The programs -/

/-- `init` allocates the empty cell, the two pointers to it, and the lock. -/
example : Queue.init =
    hl_val(λ _, let node := ref(none()); ((ref(node), ref(node)), v(&TicketLock.init) #())) :=
  rfl

/-- `enqueue` appends a cell under the lock. -/
example : enqueue = hl_val(λ q x, let lock := snd(q); v(&TicketLock.acquire) lock;
    let tptr := snd(fst(q)); let t := !tptr; let newt := ref(none()); t ← some((x, newt));
    tptr ← newt; v(&TicketLock.release) lock) := rfl

/-- `dequeue` takes out the first cell under the lock. -/
example : dequeue = hl_val(λ q, let lock := snd(q); v(&TicketLock.acquire) lock;
    let hptr := fst(fst(q)); let h := !hptr;
    match !h with
    | none() => v(&TicketLock.release) lock; none()
    | some(node) => hptr ← snd(node); free(h); v(&TicketLock.release) lock; some(fst(node))) :=
  rfl

/-- The queue is the triple `((hptr, tptr), lock)`, nested to the left. -/
example (lhptr ltptr : Loc) (tl : Val) :
    vQueue lhptr ltptr tl = .pair (.pair (.lit (.loc lhptr)) (.lit (.loc ltptr))) tl :=
  rfl

/-! ## A client -/

/-- A client that makes a queue, puts `#1` in it and takes an element out. -/
def client : Val :=
  hl_val(λ _, let q := v(&Queue.init) #(); v(&enqueue) q #1; v(&dequeue) q)

section Client
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The client, from `init_spec`, `enqueue_spec` and `dequeue_spec`: the elements are `#1`, the
inbox `g` is made at the layer `ℓ` after the queue and is the worker's, and the obligation `k`
of the element leaves its parent `p`. -/
theorem client_spec : ∃ μ : Measure, ∀ (G : S.Know) (i : ThreadId) (D : OblIds) (ℓ : Layer),
    1 ≤ ℓ → ∀ (m : Measure) (p : Parent) (K : OblIds) (k : OblId),
    l{{ thCarriers i D ∗ ([∗set] d ∈ D, Obl.fuel d 1 μ) ∗ thKids i D ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        Obl.fuel k ℓ.succ.succ 1 }}
      hl(v(&client) #()) @ G ; i ; ⊤
    l{{ (x : Val), RET x; Par.kids p (K \ {k}) ∗ ∃ (γ : QueueName) (g : OblId), ⌜g ∉ D⌝ ∗
        dequeueRes m true g i (D.insert g) (fun v _ => iprop(⌜v = hl_val(#1)⌝)) γ ℓ x }} := by
  obtain ⟨μi, hinit⟩ := init_spec (S := S)
  obtain ⟨μe, henq⟩ := enqueue_spec (S := S)
  obtain ⟨μd, hdeq⟩ := dequeue_spec (S := S)
  refine ⟨5 + μi + (μe + μd), fun G i D ℓ hℓ m p K k => ?_⟩
  lwp_start
  iintro ⟨HD, Fs, HKi, HK, %hk, Fk⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fsq⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨HF, Fsi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  imod Obl.fuel_layer_mono_set D (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fsi with Fsi
  unfold client
  lwp_pures
  lwp_apply hinit G i D $$ [$HD $Fsi] with %ql %γ ⟨HT, HD, Hmk⟩
  imod Hmk $$ %⊤ %(fun v _ => code(⌜v = hl_val(#1)⌝)) [] with Hq
  · ipureintro
    solve_ndisj
  imod Obl.new ⊤ (.thread i) D D ℓ (4 + (μe + μd)) $$ [] HKi HD with
    ⟨%g, %hg, HKi, HD, Kg, Ag, Fg, #Wg⟩
  · iapply Par.le_thread
  imod isQueue_initialize ql γ ℓ _ g $$ Hq Kg Wg Ag with ⟨#Hq, Hw⟩
  icases (Obl.fuel_add g ℓ _ _).1 $$ Fg with ⟨Fgs, Fg⟩
  ihave HF := Obl.fuels_insert _ g ℓ _ $$ Fgs HF
  imod Obl.fuel_layer_mono g (ℓ₁ := 1) _ hℓ $$ Fg with Fg
  ihave Fs := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 1 (μe + μd)) hg).2 $$ [Fg Fsq]
  · iframe Fg Fsq
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fse, Fsd⟩
  lwp_pures
  lwp_apply henq G i (D.insert g) ql hl_val(#1) γ ℓ _ p K {k} $$
      [$HD $Fse $HKi $HK $Hq Fk] with ⟨HT, HD, HKi, HK⟩
  · isplitr
    · ipureintro
      exact fun z hz => (LawfulSet.mem_singleton.1 hz) ▸ hk
    isplitl [Fk]
    · iapply (BigSepS.bigSepS_singleton (Φ := fun b => Obl.fuel b ℓ.succ.succ 1)).2 $$ Fk
    ipureintro
    trivial
  lwp_pures
  lwp_apply hdeq G i (D.insert g) ql γ ℓ _ m true g $$ [$HD $Fsd $HKi $Hq Hw] with %x ⟨HT, Hx⟩
  · iexact Hw
  iapply HΦ
  iframe HT HK
  iexists γ, g
  iframe Hx
  ipureintro
  exact hg

/-! ## Codes and guarantees -/

/-- A queue whose elements are queues: the family names another queue. -/
example (ql ql' : Val) (γ γ' : QueueName) (ℓ ℓ' : Layer) (φ : Val → OblIds → S.Code) :
    HasCode S.level (isQueue ql γ ℓ (fun _ _ => code(isQueue ql' γ' ℓ' φ))) :=
  inferInstance

/-- Elements of the shape of tasks, `∃ f a, ⌜v = (f, a)⌝ ∗ P f a B` for a family of codes `P`. -/
example (ql : Val) (γ : QueueName) (ℓ : Layer) (P : Val → Val → OblIds → S.Code) :
    HasCode S.level
      (isQueue ql γ ℓ (fun v B => code(∃ f a : Val, ⌜v = hl_val((&f, &a))⌝ ∗ P f a B))) :=
  inferInstance

/-- A queue that is not installed yet has a code. -/
example (ql : Val) (γ : QueueName) (φ : Val → OblIds → S.Code) :
    HasCode S.level (isQueueInit ql γ φ) :=
  inferInstance

/-- The guarantee of the handle. -/
example (ql : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → S.Code) :
    ⊢ isQueue ql γ ℓ φ ⊨ₜ[2] queueTrSpec ql :=
  GuarOfAt.guar_of

/-- A queue and one that is not installed yet: the guarantee of each handle, inferred through
the separating conjunction. -/
example (ql ql' : Val) (γ γ' : QueueName) (ℓ : Layer) (φ φ' : Val → OblIds → S.Code) :
    ⊢ iprop(isQueue ql γ ℓ φ ∗ isQueueInit ql' γ' φ') ⊨ₜ[2]
      (queueTrSpec ql ∧ₜ queueTrSpec ql') :=
  IntoGuarAt.into_guar

end Client

/-! ## The library closed -/

/-- The signature of the queue: the lock's five resources and the two ghost variables. -/
abbrev queueSig : Sig :=
  heapSig (ExtRes := GenMap (GhostMapR Int (Option OblId) IntMap) × GenMap (GhostVarR Int) ×
      GenMap (GhostVarR Unit) × GenMap (GhostVarR (List (Val × OblIds))) ×
      GenMap (GhostVarR OblId))
    (ExtRes₁ := GenMap (GhostMapR Int TicketInfo IntMap) × GenMap LockLevelR)

example : GhostMapIn Int TicketInfo IntMap queueSig.Base := inferInstance
example : GhostMapIn Int (Option OblId) IntMap queueSig.Base := inferInstance
example : Component (GenMap (GhostVarR Int)) queueSig.Base := inferInstance
example : Component (GenMap LockLevelR) queueSig.Base := inferInstance
example : Component (GenMap (GhostVarR Unit)) queueSig.Base := inferInstance
example : Component (GenMap (GhostVarR (List (Val × OblIds)))) queueSig.Base := inferInstance
example : Component (GenMap (GhostVarR OblId)) queueSig.Base := inferInstance

/-- The client at the closed signature: an instance of its specification. -/
example := client_spec (S := queueSig)

/-! ## The runs -/

/-- The queue's lock makes release progress, and with a monotone `next` every pending ticket is
served. -/
example (ql : Val) (τ : Trace (EventCfg Exp State Empty)) (h : queueTrSpec ql τ)
    (hmon : ∀ next curr : Loc, ∀ tl, tl = vLock next curr → nextMonotone next τ) :
    ∃ lhptr ltptr next curr : Loc,
      ql = vQueue lhptr ltptr (vLock next curr) ∧ starvationFree next curr τ := by
  obtain ⟨lhptr, ltptr, next, curr, hql, hrp⟩ := release_progress ql τ h
  exact ⟨lhptr, ltptr, next, curr, hql,
    releaseProgress_starvationFree next curr τ hrp (hmon next curr _ rfl)⟩

end LantanaTest.HeapLang.Lib.Queue

end
