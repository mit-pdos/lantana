/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Queue
public import Lantana.Budget.HeapLang.Examples.TicketLock

/-! # A queue protected by a ticket lock, with units

The specifications `init_spec`, `enqueue_spec` and `dequeue_spec` of
`Lantana.HeapLang.Examples.Queue` with `Budget.unit` in place of a measure, against the lock of
`TicketLock.Budgeted` at the layer `lockLayer`.  The invariant `queueInv` stores for each element
a paid cost of one step per move, and `dequeueRes` returns the new obligations with a seed and
a cost that the caller chooses.
`isQueue`, `isQueueInit`, `isQueue_initialize` and the guarantees are restated for the new lock.
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Queue.Budgeted

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock (TicketLockG)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The layer of the queue's lock: the lowest one that has a layer below, for the gas of the
unlock obligation. -/
abbrev lockLayer : Layer := 1

/-! ## Definitions -/

attribute [local instance high] rankEq_max_one_succ_succ

section Defs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [HeapGS GF.I GF.G]
  [TicketLockG GF]
  [FairChoices Idx] [QueueG GF]

/-- The invariant: the inbox `g` (at layer `ℓ`) has the obligations of the queued elements as
children, and the obligations of the `n`-th element have paid `n + 1` moves at layer `ℓ.succ`. -/
def queueInv (ℓ : Layer) (γq γd : GName) : IProp GF :=
  iprop(∃ (vs : List (Val × OblIds)) (g : OblId), qgQueue γq vs (1 : Qp).half ∗
    (γd ↪VAR{.own (1 : Qp).half} g) ∗ ⌜DisjointList (vs.map Prod.snd)⌝ ∗
    oblKids g (unionList (vs.map Prod.snd)) ∗ Wit.layer g ℓ ∗
    [∗list] n ↦ B ∈ vs.map Prod.snd, Budget.paid B ℓ.succ (.steps (n + 1)))

instance queueInv_hasRank (ℓ : Layer) (γq γd : GName) :
    HasRank (queueInv (GF := GF) ℓ γq γd) Rank.zero := by
  unfold queueInv; infer_instance

/-- The queue `ql`: its invariant, and its lock, which is alive and at the layer `lockLayer`. -/
def isQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → IProp GF) {s : GF.I}
    [∀ v B, HasRank (φ v B) s] : IProp GF :=
  iprop(∃ (lhptr ltptr : Loc) (tl : Val), ⌜ql = vQueue lhptr ltptr tl⌝ ∧
    inv invN (queueInv ℓ γ.γq γ.γd) ∗ (γ.tl ↪LOCK_AL{.discard}) ∗
    (γ.tl ↪LOCK_CF{.discard} lockLayer) ∗
    TicketLock.Budgeted.isFairLockAlive tl γ.tl (queueLock φ γ.γq lhptr ltptr))

instance isQueue_hasRank (ql : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → IProp GF)
    {s : GF.I} [∀ v B, HasRank (φ v B) s] :
    HasRank (isQueue ql γ ℓ φ) (Rank.succ (Rank.succ s)) := by
  unfold isQueue; infer_instance

/-- A queue whose invariant is not installed yet. -/
def isQueueInit (ql : Val) (γ : QueueName) (φ : Val → OblIds → IProp GF) {s : GF.I}
    [∀ v B, HasRank (φ v B) s] : IProp GF :=
  iprop(∃ (lhptr ltptr : Loc) (tl : Val), ⌜ql = vQueue lhptr ltptr tl⌝ ∧
    qgQueue γ.γq [] (1 : Qp).half ∗ (γ.γd ↪VAR (0 : OblId)) ∗ (γ.tl ↪LOCK_AL{.discard}) ∗
    (γ.tl ↪LOCK_CF{.discard} lockLayer) ∗
    TicketLock.Budgeted.isFairLockAlive tl γ.tl (queueLock φ γ.γq lhptr ltptr))

instance isQueueInit_hasRank (ql : Val) (γ : QueueName) (φ : Val → OblIds → IProp GF)
    {s : GF.I} [∀ v B, HasRank (φ v B) s] :
    HasRank (isQueueInit ql γ φ) (Rank.succ (Rank.succ s)) := by
  unfold isQueueInit; infer_instance

/-- What `dequeue` gives back, by the shape of its result: the new inbox `ng` of the worker and
the new container `g` of a dequeued element come with a seed and the cost `κ` paid at the layer
`ℓ`. -/
def dequeueRes (κ : Budget.Cost) (b : Bool) (wg : OblId) (i : ThreadId) (G : OblIds)
    (φ : Val → OblIds → IProp GF) (γ : QueueName) (ℓ : Layer) : Val → IProp GF
  | .injL (.lit .unit) =>
    if b then iprop(∃ ng : OblId, thKids i (G.insert ng) ∗ thCarriers i (G.insert ng) ∗
      ⌜ng ∉ G⌝ ∗ worker γ ng ∗ oblKids wg ∅ ∗ Obl.assigned wg 1 ∗ Obl.fuel ng ℓ 1 ∗
      Budget.paid {ng} ℓ κ)
    else iprop(thKids i G ∗ thCarriers i G)
  | .injR v => iprop(∃ (g : OblId) (B : OblIds), φ v B ∗ oblKids g B ∗ Obl.assigned g 1 ∗
      Obl.fuel g ℓ 1 ∗ Budget.paid {g} ℓ κ ∗ ⌜g ∉ G⌝ ∗
      if b then iprop(∃ ng : OblId, thKids i ((G.insert g).insert ng) ∗
        thCarriers i ((G.insert g).insert ng) ∗ ⌜ng ∉ G ∧ g ≠ ng⌝ ∗
        worker γ ng ∗ oblKids wg ∅ ∗ Obl.assigned wg 1 ∗ Obl.fuel ng ℓ 1 ∗
        Budget.paid {ng} ℓ κ)
      else iprop(thKids i (G.insert g) ∗ thCarriers i (G.insert g)))
  | _ => iprop(False)

omit [InvGS GF] [HeapGS GF.I GF.G] [TicketLockG GF] [FairChoices Idx] in
/-- The result of `dequeue` is `none` or `some v`. -/
theorem dequeueRes_cases (κ : Budget.Cost) (b : Bool) (wg : OblId) (i : ThreadId) (G : OblIds)
    (φ : Val → OblIds → IProp GF) (γ : QueueName) (ℓ : Layer) (x : Val) :
    dequeueRes κ b wg i G φ γ ℓ x ⊢ ⌜x = vNone ∨ ∃ v, x = .injR v⌝ := by
  match x with
  | .injL (.lit .unit) => exact pure_intro (.inl rfl)
  | .injR v => exact pure_intro (.inr ⟨v, rfl⟩)
  | .lit _ | .rec_ _ _ _ | .pair _ _ | .injL (.lit (.int _)) | .injL (.lit (.bool _))
  | .injL (.lit .poison) | .injL (.lit (.loc _)) | .injL (.rec_ _ _ _) | .injL (.pair _ _)
  | .injL (.injL _) | .injL (.injR _) => exact false_elim

omit [InvGS GF] [HeapGS GF.I GF.G] [TicketLockG GF] [QueueG GF] [FairChoices Idx] in
/-- The paid moves of the elements behind the head, which move up one position: one move each
is left for their move to a new inbox. -/
theorem queueFuels_shift (L : List OblIds) (ℓ : Layer) :
    ([∗list] n ↦ B ∈ L, Budget.paid (PROP := IProp GF) B ℓ (.steps (n + 1 + 1))) ⊢
      ([∗list] n ↦ B ∈ L, Budget.paid B ℓ (.steps (n + 1))) ∗
      ([∗list] B ∈ L, Budget.seed B ℓ) :=
  (BigSepL.bigSepL_mono_of_forall fun {n _} =>
    (Budget.paid_steps_add (n + 1) 1).1.trans (sep_mono_right Budget.paid_steps_one.1)).trans
    BigSepL.bigSepL_sep_eqv.mp

instance isQueue_persistent (ql : Val) (γ : QueueName) (ℓ : Layer)
    (φ : Val → OblIds → IProp GF) {s : GF.I} [∀ v B, HasRank (φ v B) s] :
    Persistent (isQueue ql γ ℓ φ) := by
  unfold isQueue; infer_instance

/-- Installing the invariant once the worker's inbox `g` (at layer `ℓ`, without children)
exists. -/
theorem isQueue_initialize (E : CoPset) (ql : Val) (γ : QueueName) (ℓ : Layer)
    (φ : Val → OblIds → IProp GF) {s : GF.I} [∀ v B, HasRank (φ v B) s] (g : OblId) :
    isQueueInit ql γ φ ⊢ oblKids g ∅ -∗ Wit.layer g ℓ -∗ Obl.assigned g 1 -∗
      |={E}=> isQueue ql γ ℓ φ ∗ worker γ g := by
  unfold isQueueInit
  iintro ⟨%lhptr, %ltptr, %tl, %hq, Q, Gd, #AL, #CF, #IFL⟩ Kg #Wg Ag
  imod ghost_var_update g $$ Gd with Gd
  icases TicketLock.ghostVar_halves _ _ $$ Gd with ⟨Gd, Gd0⟩
  imod inv_alloc invN E (queueInv ℓ γ.γq γ.γd) $$ [Q Gd0 Kg] with #I
  · unfold queueInv
    iexists [], g
    simp only [List.map_nil, unionList_nil]
    iframe Q Gd0 Wg Kg
    isplitr
    · ipureintro
      exact disjointList_nil
    · iempintro
  imodintro
  unfold isQueue worker
  iframe Gd Ag
  iexists lhptr, ltptr, tl
  isplitr
  · ipureintro
    exact hq
  iframe I AL CF IFL

end Defs

/-! ## Specifications -/

/-- The depth of `init`, which calls the lock's `init`. -/
abbrev initDepth : Depth := Depth.above [TicketLock.Budgeted.initDepth]

/-- The depth of `enqueue`, which calls the lock's `acquire` and `release`. -/
abbrev enqueueDepth : Depth :=
  Depth.above [TicketLock.Budgeted.acquireDepth, TicketLock.Budgeted.releaseDepth]

/-- The depth of `dequeue`, which calls the lock's `acquire` and `release`. -/
abbrev dequeueDepth : Depth :=
  Depth.above [TicketLock.Budgeted.acquireDepth, TicketLock.Budgeted.releaseDepth]

/-- The rest of the body of `dequeue`, which a new obligation pays at its own layer. -/
abbrev dequeueCost : Budget.Cost :=
  .gas (Depth.inner [TicketLock.Budgeted.acquireDepth, TicketLock.Budgeted.releaseDepth])

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [HeapGS GF.I GF.G]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF]

/-- Creating a queue whose element predicate `φ ql` may depend on the queue `ql`. -/
theorem init_spec (L : Layer) (φ : Val → Val → OblIds → IProp GF) {s : GF.I}
    [∀ ql v B, HasRank (φ ql v B) s] (i : ThreadId) (G : OblIds) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          Budget.unit G L initDepth }}}
        hl(v(&init) #()) @ i
      l{{{ (ql : Val) (γ : QueueName), RET ql; threadExpr i C hl(&ql) ∗
        thCarriers i G ∗ isQueueInit ql γ (φ ql) }}} := by
  iintro %Φ !> ⟨HT, HG, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold init
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  lwp_bind hl(allocn(#1, v(none()))) HT
  gas_fuel HF1
  iapply lwp_alloc (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %node ⟨HT, ⟨HG, -⟩, Hnode, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock.init) #()) HT
  gas_unit HB : TicketLock.Budgeted.initDepth
  iapply TicketLock.Budgeted.init_spec L lockLayer i G ⊤ _ $$ [HT HG HB]
  · iframe
  iintro %tl %γl ⟨HT, HG, AL, CF, Hmk⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  imod TicketLock.lock_alive_persist γl _ $$ AL with #AL
  imod TicketLock.lock_config_persist γl _ lockLayer $$ CF with #CF
  lwp_bind hl(allocn(#1, #node)) HT
  gas_fuel HF1
  iapply lwp_alloc (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %ltptr ⟨HT, ⟨HG, -⟩, Hlt, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_bind hl(allocn(#1, #node)) HT
  gas_fuel HF1
  iapply lwp_alloc (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %lhptr ⟨HT, ⟨HG, -⟩, Hlh, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  imod ghost_var_alloc (G := GF.G) ([] : List (Val × OblIds)) with ⟨%γq, Q⟩
  icases TicketLock.ghostVar_halves γq _ $$ Q with ⟨Q, Q0⟩
  imod ghost_var_alloc (G := GF.G) (0 : OblId) with ⟨%γd, Gd⟩
  imod Hmk $$ %⊤ %(queueLock (φ (vQueue lhptr ltptr tl)) γq lhptr ltptr) %_ %inferInstance
    [Hlh Hlt Hnode Q0] with #IFL
  · unfold queueLock qgQueue
    iexists node, node, []
    iframe Hlh Hlt Q0
    unfold contents
    iframe Hnode
    ipureintro
    rfl
  imod TicketLock.Budgeted.isFairLock_register_alive ⊤ tl γl _ (fun _ _ => CoPset.mem_full)
    $$ IFL AL with #IFLA
  iapply lwp_value'
  iapply HΦ $$ %(vQueue lhptr ltptr tl) %⟨γl, γq, γd⟩
  iframe HT HG
  unfold isQueueInit qgQueue
  iexists lhptr, ltptr, tl
  isplitr
  · ipureintro
    rfl
  iframe Q Gd AL CF IFLA

/-- Enqueuing `x` with its obligations `B`: they move from their parent `p` into the worker's
inbox; their seed at layer `ℓ.succ.succ` pays the move and one move per element ahead. -/
theorem enqueue_spec (L : Layer) (h : lockLayer < L) (i : ThreadId) (G : OblIds)
    (p : Parent) (K B : OblIds) (φ : Val → OblIds → IProp GF) {s : GF.I}
    [∀ v B, HasRank (φ v B) s] (γ : QueueName) (ℓ : Layer) (ql x : Val) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&enqueue) v(&ql) v(&x)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G L enqueueDepth ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
          Budget.seed B ℓ.succ.succ ∗ φ x B ∗ isQueue ql γ ℓ φ }}}
        hl(v(&enqueue) v(&ql) v(&x)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ B) }}} := by
  iintro %Φ !> ⟨HT, HKi, HG, HB, HK, %hBK, HFB, Hφ, #IQ⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold isQueue
  icases IQ with ⟨%lhptr, %ltptr, %tl, %hql, #IQ, #AL, #CF, #IFLA⟩
  subst hql
  ihave #IFL := TicketLock.Budgeted.isFairLockAlive_isFairLock _ _ _ $$ IFLA
  unfold enqueue
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock.acquire) v(&tl)) HT
  gas_unit HU : TicketLock.Budgeted.acquireDepth
  iapply TicketLock.Budgeted.acquire_spec L i G tl γ.tl .discard .discard lockLayer h
    (queueLock φ γ.γq lhptr ltptr) ⊤ (fun _ _ => CoPset.mem_full) _ $$ [HT HKi HG HU]
  · iframe HT HKi HG HU AL CF IFL
  iintro %κu ⟨HT, %hκu, HKi, HG, Kκ, Fκ, -, -, LT, HR⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  imod Budget.gas_part (L' := 0) (by layer_lt) κu $$ Fκ HGas with ⟨HGas, HGκ⟩
  unfold queueLock
  icases HR with ⟨%lh, %lt, %vs, Plh, Plt, Q, QC⟩
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(!#ltptr) HT
  gas_fuel HF1
  iapply lwp_load (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Plt]
  · iframe HT Plt
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Plt⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  lwp_bind hl(allocn(#1, v(none()))) HT
  gas_fuel HF1
  iapply lwp_alloc (G := G.insert κu) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %newt ⟨HT, ⟨HG, -⟩, Pnewt, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  icases contents_enqueue φ vs lh lt $$ QC with ⟨Plt', QC⟩
  lwp_bind hl(#lt ← v(injr((&x, #newt)))) HT
  gas_fuel HF1
  iapply lwp_store (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Plt']
  · iframe HT Plt'
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Plt'⟩
  ihave QC := QC $$ %x %B %newt Plt' Hφ Pnewt
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(#ltptr ← #newt) HT
  gas_fuel HF1
  iapply lwp_store (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Plt]
  · iframe HT Plt
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Plt⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  ihave Hup : |={⊤}=>m (qgQueue γ.γq (vs ++ [(x, B)]) (1 : Qp).half ∗ Par.kids p (K \ B)) $$
    [Q HK HFB]
  · ihave Hacc := inv_acc (E := ⊤) (N := invN) (P := queueInv ℓ γ.γq γ.γd)
      (fun _ _ => CoPset.mem_full) $$ IQ
    ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
    imod Hacc with ⟨Hinv, Hclose⟩
    unfold queueInv
    icases Hinv with ⟨%vs0, %g, Q0, Gd, %hdis, Kg, #Wg, Fq⟩
    unfold qgQueue
    ihave %h := ghost_var_agree _ _ _ _ _ $$ Q Q0
    subst h
    imod ghost_var_update_halves (vs ++ [(x, B)]) γ.γq vs vs $$ Q Q0 with ⟨Q, Q0⟩
    imod Budget.seed_paid (L := ℓ.succ) (by layer_lt)
      (.seq (.steps 1) (.steps ((vs.map Prod.snd).length + 1))) $$ HFB with HFB
    icases (Budget.paid_seq _ _).1 $$ HFB with ⟨HFB1, HFBq⟩
    ihave HFB1 := Budget.paid_steps_one.1 $$ HFB1
    iunfold Budget.seed at HFB1
    imod Obl.move_obl_set (⊤ \ ↑invN) p g K _ B ℓ hBK $$ Wg HK Kg [HFB1] with ⟨%hdisB, HK, Kg⟩
    · iapply BigSepS.bigSepS_impl $$ HFB1
      imodintro
      iintro %b %_ Hb
      iexists ℓ.succ
      iframe Hb
      ipureintro
      layer_lt
    imod Hclose $$ [Q0 Gd Kg Fq HFBq] with -
    · iexists vs ++ [(x, B)], g
      iframe Q0 Gd Wg
      rw [List.map_append, unionList_append, List.map_singleton, unionList_singleton]
      isplitr
      · ipureintro
        refine disjointList_append_disjoint_iff.mpr ⟨hdis, disjointList_singleton B, ?_⟩
        rw [unionList_singleton]
        exact LawfulSet.disjoint_symm hdisB
      isplitl [Kg]
      · iapply Par.kids_congr _ $$ Kg
        intro z
        rw [LawfulSet.mem_union, LawfulSet.mem_union]
        exact Or.comm
      iapply BigSepL.bigSepL_snoc.mpr
      iframe Fq HFBq
    imodintro
    iframe Q HK
  imod Hup with ⟨Q, HK⟩
  gas_unit HU : TicketLock.Budgeted.releaseDepth at 0
  iapply TicketLock.Budgeted.release_spec 0 i (G.insert κu) tl γ.tl .discard
    (queueLock φ γ.γq lhptr ltptr) κu ⊤ (fun _ _ => CoPset.mem_full) C
    $$ [HT HKi HG HU Kκ LT Plh Plt Q QC]
  · unfold queueLock
    iframe HT HKi HG HU Kκ LT AL IFL
    isplitr
    · ipureintro
      simp
    iexists lh, newt, vs ++ [(x, B)]
    iframe
  iintro ⟨HT, HKi, HG, -⟩
  have hG : ∀ z, z ∈ (G.insert κu).erase κu ↔ z ∈ G := by
    intro z
    simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert]
    grind
  iapply HΦ
  iframe HT HK
  isplitl [HKi]
  · iapply Par.kids_congr hG $$ HKi
  · iapply Th.carriers_congr hG $$ HG

/-- Dequeuing gives back `dequeueRes`: the worker (`b = true`) gets a fresh inbox, a dequeued
element's obligations move into a fresh container below the thread, and both come with a seed
and the cost `κ` paid at the layer `ℓ`. -/
theorem dequeue_spec (L : Layer) (h : lockLayer < L) (κ : Budget.Cost) (b : Bool)
    (wg : OblId) (i : ThreadId) (G : OblIds) (φ : Val → OblIds → IProp GF) {s : GF.I}
    [∀ v B, HasRank (φ v B) s] (γ : QueueName) (ℓ : Layer) (ql : Val) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&dequeue) v(&ql)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L dequeueDepth ∗ (if b then worker γ wg else iprop(True)) ∗
          isQueue ql γ ℓ φ }}}
        hl(v(&dequeue) v(&ql)) @ i
      l{{{ (x : Val), RET x; threadExpr i C hl(&x) ∗
        dequeueRes κ b wg i G φ γ ℓ x }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, HW, #IQ⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold isQueue
  icases IQ with ⟨%lhptr, %ltptr, %tl, %hql, #IQ, #AL, #CF, #IFLA⟩
  subst hql
  ihave #IFL := TicketLock.Budgeted.isFairLockAlive_isFairLock _ _ _ $$ IFLA
  unfold dequeue
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock.acquire) v(&tl)) HT
  gas_unit HU : TicketLock.Budgeted.acquireDepth
  iapply TicketLock.Budgeted.acquire_spec L i G tl γ.tl .discard .discard lockLayer h
    (queueLock φ γ.γq lhptr ltptr) ⊤ (fun _ _ => CoPset.mem_full) _ $$ [HT HK HG HU]
  · iframe HT HK HG HU AL CF IFL
  iintro %κu ⟨HT, %hκu, HK, HG, Kκ, Fκ, -, -, LT, HR⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  imod Budget.gas_part (L' := 0) (by layer_lt) κu $$ Fκ HGas with ⟨HGas, HGκ⟩
  unfold queueLock
  icases HR with ⟨%lh, %lt, %vs, Plh, Plt, Q, QC⟩
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(!#lhptr) HT
  gas_fuel HF1
  iapply lwp_load (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Plh]
  · iframe HT Plh
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Plh⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  cases vs with
  | nil =>
    icases (contents_nil φ lh lt).mp $$ QC with ⟨%hlt, Pl⟩
    subst hlt
    lwp_bind hl(!#lh) HT
    gas_fuel HF1
    iapply lwp_load (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Pl]
    · iframe HT Pl
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨HG, -⟩, Pl⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    gas_step
    gas_step
    gas_step
    lwp_expr_simp
    lwp_bind hl(v(&TicketLock.release) v(&tl)) HT
    cases b with
    | false =>
      gas_unit HU : TicketLock.Budgeted.releaseDepth at 0
      iapply TicketLock.Budgeted.release_spec 0 i (G.insert κu) tl γ.tl .discard
        (queueLock φ γ.γq lhptr ltptr) κu ⊤ (fun _ _ => CoPset.mem_full) _
        $$ [HT HK HG HU Kκ LT Plh Plt Q Pl]
      · unfold queueLock
        iframe HT HK HG HU Kκ LT AL IFL
        isplitr
        · ipureintro
          simp
        iexists lh, lh, []
        iframe Plh Plt Q
        iapply (contents_nil φ lh lh).mpr
        iframe Pl
        ipureintro
        rfl
      iintro ⟨HT, HK, HG, -⟩
      ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
      lwp_expr_simp
      have hG : ∀ z, z ∈ (G.insert κu).erase κu ↔ z ∈ G := by
        intro z
        simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert]
        grind
      ihave HK := Par.kids_congr hG $$ HK
      ihave HG := Th.carriers_congr hG $$ HG
      gas_step
      gas_step
      lwp_expr_simp
      gas_step
      iapply lwp_value'
      iapply HΦ
      iframe HT
      simp only [dequeueRes, Bool.false_eq_true, ite_false]
      iframe HK HG
    | true =>
      simp only [↓reduceIte]
      unfold worker
      icases HW with ⟨Gw, Aw⟩
      ihave Hup : |={⊤}=>m (∃ ng : OblId, ⌜ng ∉ G.insert κu⌝ ∗
          thKids i ((G.insert κu).insert ng) ∗ thCarriers i ((G.insert κu).insert ng) ∗
          oblKids wg ∅ ∗ (γ.γd ↪VAR{.own (1 : Qp).half} ng) ∗ Obl.assigned ng 1 ∗
          Obl.fuel ng ℓ 1 ∗ Budget.paid {ng} ℓ (.seq dequeueCost κ) ∗
          qgQueue γ.γq [] (1 : Qp).half) $$ [HK HG Gw Q]
      · ihave Hacc := inv_acc (E := ⊤) (N := invN) (P := queueInv ℓ γ.γq γ.γd)
          (fun _ _ => CoPset.mem_full) $$ IQ
        ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
        imod Hacc with ⟨Hinv, Hclose⟩
        unfold queueInv
        icases Hinv with ⟨%vs0, %g, Q0, Gd, %hdis, Kg, #Wg, Fq⟩
        unfold qgQueue
        ihave %h := ghost_var_agree γ.γq [] _ vs0 _ $$ Q Q0
        subst vs0
        ihave %h := ghost_var_agree γ.γd wg _ g _ $$ Gw Gd
        subst g
        imod Budget.new_paid (⊤ \ ↑invN) (.thread i) (G.insert κu) (G.insert κu) ℓ
          (.seq dequeueCost κ) $$ [] HK HG with ⟨%ng, %hng, HK, HG, Kng, Ang, Fng, HGng, #Wng⟩
        · iapply Par.le_thread
        imod ghost_var_update_halves ng γ.γd wg wg $$ Gw Gd with ⟨Gw, Gd⟩
        imod Hclose $$ [Q0 Gd Kng Fq] with -
        · iexists [], ng
          iframe Q0 Gd Wng Fq
          isplitr
          · ipureintro
            exact disjointList_nil
          iapply Par.kids_congr _ $$ Kng
          intro z
          exact Iff.rfl
        imodintro
        iexists ng
        iframe HK HG Gw Ang Fng HGng Q
        isplitr
        · ipureintro
          exact hng
        iapply Par.kids_congr _ $$ Kg
        intro z
        exact Iff.rfl
      imod Hup with ⟨%ng, %hng, HK, HG, Kwg, Gw, Ang, Fng, HGng, Q⟩
      icases (Budget.paid_seq _ _).1 $$ HGng with ⟨HGng, Png⟩
      ihave HGng := (Budget.paid_gas _).1 $$ HGng
      gas_unit HU : TicketLock.Budgeted.releaseDepth at 0
      iapply TicketLock.Budgeted.release_spec 0 i ((G.insert κu).insert ng) tl γ.tl .discard
        (queueLock φ γ.γq lhptr ltptr) κu ⊤ (fun _ _ => CoPset.mem_full) _
        $$ [HT HK HG HU Kκ LT Plh Plt Q Pl]
      · unfold queueLock
        iframe HT HK HG HU Kκ LT AL IFL
        isplitr
        · ipureintro
          simp
        iexists lh, lh, []
        iframe Plh Plt Q
        iapply (contents_nil φ lh lh).mpr
        iframe Pl
        ipureintro
        rfl
      iintro ⟨HT, HK, HG, -⟩
      ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
      lwp_expr_simp
      have hG : ∀ z, z ∈ ((G.insert κu).insert ng).erase κu ↔ z ∈ G.insert ng := by
        intro z
        simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert]
        grind
      ihave HK := Par.kids_congr hG $$ HK
      ihave HG := Th.carriers_congr hG $$ HG
      gas_step
      gas_step
      lwp_expr_simp
      gas_step
      iapply lwp_value'
      iapply HΦ
      iframe HT
      simp only [dequeueRes, ↓reduceIte]
      iexists ng
      unfold worker
      iframe HK HG Gw Ang Kwg Aw Fng Png
      ipureintro
      intro h
      exact hng (Std.ExtTreeSet.mem_insert.mpr (.inr h))
  | cons a vs =>
    obtain ⟨v, B⟩ := a
    icases (contents_cons φ v B vs lh lt).mp $$ QC with ⟨%ln, Pl, Hφ, QC⟩
    lwp_bind hl(!#lh) HT
    gas_fuel HF1
    iapply lwp_load (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Pl]
    · iframe HT Pl
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨HG, -⟩, Pl⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    gas_step
    gas_step
    gas_step
    lwp_expr_simp
    gas_step
    lwp_expr_simp
    lwp_bind hl(#lhptr ← #ln) HT
    gas_fuel HF1
    iapply lwp_store (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Plh]
    · iframe HT Plh
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨HG, -⟩, Plh⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    gas_step
    gas_step
    lwp_expr_simp
    lwp_bind hl(free(#lh)) HT
    gas_fuel HF1
    iapply lwp_free (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Pl]
    · iframe HT Pl
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨HG, -⟩, -⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    gas_step
    gas_step
    lwp_expr_simp
    ihave Hup : |={⊤}=>m (∃ g : OblId, ⌜g ∉ G.insert κu⌝ ∗ thKids i ((G.insert κu).insert g) ∗
        thCarriers i ((G.insert κu).insert g) ∗
        oblKids g B ∗ Obl.assigned g 1 ∗ Obl.fuel g ℓ 1 ∗
        Budget.paid {g} ℓ (.seq dequeueCost κ) ∗ qgQueue γ.γq vs (1 : Qp).half ∗
        ([∗list] B' ∈ vs.map Prod.snd, Budget.seed B' ℓ.succ)) $$ [HK HG Q]
    · ihave Hacc := inv_acc (E := ⊤) (N := invN) (P := queueInv ℓ γ.γq γ.γd)
        (fun _ _ => CoPset.mem_full) $$ IQ
      ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
      imod Hacc with ⟨Hinv, Hclose⟩
      unfold queueInv
      icases Hinv with ⟨%vs0, %g0, Q0, Gd, %hdis, Kg0, #Wg0, Fq⟩
      unfold qgQueue
      ihave %h := ghost_var_agree γ.γq ((v, B) :: vs) _ vs0 _ $$ Q Q0
      subst vs0
      obtain ⟨hdisB, hdis⟩ := disjointList_cons_iff.mp hdis
      imod ghost_var_update_halves vs γ.γq _ _ $$ Q Q0 with ⟨Q, Q0⟩
      imod Budget.new_paid (⊤ \ ↑invN) (.thread i) (G.insert κu) (G.insert κu) ℓ
        (.seq dequeueCost κ) $$ [] HK HG with ⟨%g, %hg, HK, HG, Kg, Ag, Fg, HGg, #Wg⟩
      · iapply Par.le_thread
      simp only [List.map_cons, unionList_cons]
      icases BigSepL.bigSepL_cons.mp $$ Fq with ⟨FB, Fq⟩
      icases queueFuels_shift (vs.map Prod.snd) ℓ.succ $$ Fq with ⟨Fq, F1⟩
      ihave FB := Budget.paid_steps_one.1 $$ FB
      iunfold Budget.seed at FB
      imod Obl.move_obl_set (⊤ \ ↑invN) (.obl g0) g (B ∪ unionList (vs.map Prod.snd)) ∅ B ℓ
        LawfulSet.union_subset_left $$ Wg Kg0 Kg [FB] with ⟨-, Kg0, Kg⟩
      · iapply BigSepS.bigSepS_impl $$ FB
        imodintro
        iintro %b %_ Hb
        iexists ℓ.succ
        isplitr
        · ipureintro
          layer_lt
        · iexact Hb
      imod Hclose $$ [Q0 Gd Kg0 Fq] with -
      · iexists vs, g0
        iframe Q0 Gd Wg0 Fq
        isplitr
        · ipureintro
          exact hdis
        iapply Par.kids_congr _ $$ Kg0
        intro z
        rw [LawfulSet.mem_diff, LawfulSet.mem_union]
        constructor
        · rintro ⟨h | h, hn⟩
          · exact absurd h hn
          · exact h
        · intro h
          exact ⟨.inr h, fun hB => hdisB z ⟨hB, h⟩⟩
      imodintro
      iexists g
      iframe HK HG Ag Fg HGg Q F1
      isplitr
      · ipureintro
        exact hg
      iapply Par.kids_congr _ $$ Kg
      intro z
      rw [LawfulSet.union_empty_right]
    imod Hup with ⟨%g, %hg, HK, HG, Kg, Ag, Fg, HGg, Q, F1⟩
    icases (Budget.paid_seq _ _).1 $$ HGg with ⟨HGg, Pg⟩
    ihave HGg := (Budget.paid_gas _).1 $$ HGg
    lwp_bind hl(v(&TicketLock.release) v(&tl)) HT
    cases b with
    | false =>
      gas_unit HU : TicketLock.Budgeted.releaseDepth at 0
      iapply TicketLock.Budgeted.release_spec 0 i ((G.insert κu).insert g) tl γ.tl .discard
        (queueLock φ γ.γq lhptr ltptr) κu ⊤ (fun _ _ => CoPset.mem_full) _
        $$ [HT HK HG HU Kκ LT Plh Plt Q QC]
      · unfold queueLock
        iframe HT HK HG HU Kκ LT AL IFL
        isplitr
        · ipureintro
          simp
        iexists ln, lt, vs
        iframe Plh Plt Q QC
      iintro ⟨HT, HK, HG, -⟩
      ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
      lwp_expr_simp
      have hG : ∀ z, z ∈ ((G.insert κu).insert g).erase κu ↔ z ∈ G.insert g := by
        intro z
        simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert]
        grind
      ihave HK := Par.kids_congr hG $$ HK
      ihave HG := Th.carriers_congr hG $$ HG
      gas_step
      gas_step
      lwp_expr_simp
      gas_step
      lwp_expr_simp
      gas_step
      iapply lwp_value'
      iapply HΦ
      iframe HT
      simp only [dequeueRes, Bool.false_eq_true, ↓reduceIte]
      iexists g, B
      iframe Hφ Kg Ag Fg Pg HK HG
      ipureintro
      intro h
      exact hg (Std.ExtTreeSet.mem_insert.mpr (.inr h))
    | true =>
      simp only [↓reduceIte]
      unfold worker
      icases HW with ⟨Gw, Aw⟩
      ihave Hup : |={⊤}=>m (∃ ng : OblId, ⌜ng ∉ (G.insert κu).insert g⌝ ∗
          thKids i (((G.insert κu).insert g).insert ng) ∗
          thCarriers i (((G.insert κu).insert g).insert ng) ∗ oblKids wg ∅ ∗
          (γ.γd ↪VAR{.own (1 : Qp).half} ng) ∗ Obl.assigned ng 1 ∗ Obl.fuel ng ℓ 1 ∗
          Budget.paid {ng} ℓ (.seq dequeueCost κ) ∗ qgQueue γ.γq vs (1 : Qp).half) $$
          [HK HG Gw Q F1]
      · ihave Hacc := inv_acc (E := ⊤) (N := invN) (P := queueInv ℓ γ.γq γ.γd)
          (fun _ _ => CoPset.mem_full) $$ IQ
        ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
        imod Hacc with ⟨Hinv, Hclose⟩
        unfold queueInv
        icases Hinv with ⟨%vs0, %g0, Q0, Gd, %hdis, Kg0, #Wg0, Fq⟩
        unfold qgQueue
        ihave %h := ghost_var_agree γ.γq vs _ vs0 _ $$ Q Q0
        subst vs0
        ihave %h := ghost_var_agree γ.γd wg _ g0 _ $$ Gw Gd
        subst g0
        imod Budget.new_paid (⊤ \ ↑invN) (.thread i) ((G.insert κu).insert g)
          ((G.insert κu).insert g) ℓ (.seq dequeueCost κ) $$ [] HK HG with
          ⟨%ng, %hng, HK, HG, Kng, Ang, Fng, HGng, #Wng⟩
        · iapply Par.le_thread
        iunfold Budget.seed at F1
        ihave F1 := bigSepL_bigSepS_unionList (vs.map Prod.snd)
          (fun b => Obl.fuel b ℓ.succ 1) $$ F1
        imod Obl.move_obl_set (⊤ \ ↑invN) (.obl wg) ng (unionList (vs.map Prod.snd)) ∅
          (unionList (vs.map Prod.snd)) ℓ LawfulSet.subset_refl $$ Wng Kg0 Kng [F1]
          with ⟨-, Kg0, Kng⟩
        · iapply BigSepS.bigSepS_impl $$ F1
          imodintro
          iintro %b %_ Hb
          iexists ℓ.succ
          isplitr
          · ipureintro
            layer_lt
          · iexact Hb
        imod ghost_var_update_halves ng γ.γd wg wg $$ Gw Gd with ⟨Gw, Gd⟩
        imod Hclose $$ [Q0 Gd Kng Fq] with -
        · iexists vs, ng
          iframe Q0 Gd Wng Fq
          isplitr
          · ipureintro
            exact hdis
          iapply Par.kids_congr _ $$ Kng
          intro z
          rw [LawfulSet.union_empty_right]
        imodintro
        iexists ng
        iframe HK HG Gw Ang Fng HGng Q
        isplitr
        · ipureintro
          exact hng
        iapply Par.kids_congr _ $$ Kg0
        intro z
        rw [LawfulSet.diff_all]
      imod Hup with ⟨%ng, %hng, HK, HG, Kwg, Gw, Ang, Fng, HGng, Q⟩
      icases (Budget.paid_seq _ _).1 $$ HGng with ⟨HGng, Png⟩
      ihave HGng := (Budget.paid_gas _).1 $$ HGng
      gas_unit HU : TicketLock.Budgeted.releaseDepth at 0
      iapply TicketLock.Budgeted.release_spec 0 i (((G.insert κu).insert g).insert ng) tl γ.tl
        .discard (queueLock φ γ.γq lhptr ltptr) κu ⊤ (fun _ _ => CoPset.mem_full) _
        $$ [HT HK HG HU Kκ LT Plh Plt Q QC]
      · unfold queueLock
        iframe HT HK HG HU Kκ LT AL IFL
        isplitr
        · ipureintro
          simp
        iexists ln, lt, vs
        iframe Plh Plt Q QC
      iintro ⟨HT, HK, HG, -⟩
      ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
      lwp_expr_simp
      have hG : ∀ z, z ∈ (((G.insert κu).insert g).insert ng).erase κu ↔
          z ∈ (G.insert g).insert ng := by
        intro z
        simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert]
        grind
      ihave HK := Par.kids_congr hG $$ HK
      ihave HG := Th.carriers_congr hG $$ HG
      gas_step
      gas_step
      lwp_expr_simp
      gas_step
      lwp_expr_simp
      gas_step
      iapply lwp_value'
      iapply HΦ
      iframe HT
      simp only [dequeueRes, ↓reduceIte]
      iexists g, B
      iframe Hφ Kg Ag Fg Pg
      isplitr
      · ipureintro
        intro h
        exact hg (Std.ExtTreeSet.mem_insert.mpr (.inr h))
      iexists ng
      unfold worker
      iframe HK HG Gw Ang Kwg Aw Fng Png
      ipureintro
      simp only [Std.ExtTreeSet.mem_insert] at hng
      grind

end Specs

/-! ## Temporal guarantees

The queue guarantees what its lock does, as in `Lantana.HeapLang.Examples.Queue`. -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [HeapGS GF.I GF.G]
  [TicketLockG GF]
  [QueueG GF] [FairChoices Idx]

theorem guar_isQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → IProp GF)
    {s : GF.I} [∀ v B, HasRank (φ v B) s] :
    ⊢@{IProp GF} isQueue ql γ ℓ φ ⊨ₜ queueTrSpec ql := by
  unfold isQueue queueTrSpec
  iapply guar_exists
  iintro %lhptr
  iapply guar_exists
  iintro %ltptr
  iapply guar_exists
  iintro %tl
  iapply guar_and (Rank.zero_le _) Rank.le_rfl
  · iapply guar_pure
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.Budgeted.guar_isFairLockAlive

/-- Clients see the queue's guarantee, not its invariant. -/
instance intoGuarAt_isQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → IProp GF)
    {s : GF.I} [∀ v B, HasRank (φ v B) s] {t : GF.I} [RankLe (Rank.succ (Rank.succ s)) t] :
    IntoGuarAt (Expr := Exp) (State := State) t (isQueue ql γ ℓ φ) (queueTrSpec ql) :=
  .mono_rank (r := Rank.succ (Rank.succ s)) ⟨guar_isQueue ql γ ℓ φ⟩

theorem guar_isQueueInit (ql : Val) (γ : QueueName) (φ : Val → OblIds → IProp GF) {s : GF.I}
    [∀ v B, HasRank (φ v B) s] :
    ⊢@{IProp GF} isQueueInit ql γ φ ⊨ₜ queueTrSpec ql := by
  unfold isQueueInit queueTrSpec
  iapply guar_exists
  iintro %lhptr
  iapply guar_exists
  iintro %ltptr
  iapply guar_exists
  iintro %tl
  iapply guar_and (Rank.zero_le _) Rank.le_rfl
  · iapply guar_pure
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.Budgeted.guar_isFairLockAlive

end Guarantee

end Lantana.HeapLang.Examples.Queue.Budgeted
