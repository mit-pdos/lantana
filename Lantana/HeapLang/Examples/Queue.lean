/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Ghost.Lib.GhostVar
public import Lantana.Algebra.ListOfSets
public import Lantana.HeapLang.Examples.TicketLock

/-! # A queue protected by a ticket lock, whose elements carry obligations

The queue of §7.2 of the paper, after Iron's queue and Transfinite Iris's `eventloop.v`. The queue
`((hptr, tptr), lock)` is a linked list of cells `some (x, next)` ending with `none`, from `!hptr`
to `!tptr`, protected by the ticket lock of `Lantana.HeapLang.Examples.TicketLock` (which cannot be
deleted: `isFairLockAlive`). `enqueue q x` appends `x`, `dequeue q` removes the head (`none` when
empty).

Each element `x` comes with a set `B` of obligations and the client's resource `φ x B`, of one
rank `s` for all elements (`[∀ v B, HasRank (φ v B) s]`). While the element is in the queue,
its obligations are children of the *inbox* `g` of the worker, an obligation owned by the worker
(`worker γ g`): enqueuing moves `B` from its parent into the inbox, dequeuing moves it into a
fresh container below the dequeuing thread.

## Ghost state

* `γq`: the list of the elements and their obligations, a ghost variable of
  `List (Val × OblIds)` (`GhostVarG`), half in the invariant `queueInv` and half in
  the lock's resource `queueLock`;
* `γd`: the current inbox, a ghost variable of `OblId`, half in the invariant and half with the
  worker.

## The invariants

`queueInv ℓ γq γd` (a plain invariant, its content is ghost) holds the inbox `g` at layer `ℓ`
with exactly the obligations of the queued elements below it (pairwise disjoint sets,
`Lantana.Algebra.ListOfSets`), and the fuel of the obligations of the `n`-th element: `n + 1`
units at layer `ℓ.succ`, one for each move to a new inbox before it is dequeued. `queueLock`
is the lock's resource: the two pointers, the cells (`contents`) and the other half of `γq`.
`queueInv` has rank zero, `queueLock φ` rank `s`, and `isQueue`, `isQueueInit` rank `s + 2`,
that of the lock.

## Specifications

The specifications (thread `i`, mask `⊤`, `∃ μ` in front): `init_spec` (measure `20 + μ_init`;
the element predicate may depend on the queue), `enqueue_spec` and `dequeue_spec`
(`100 + μ_acquire + μ_release`; the callers' fuel is at layer `1` since the lock is at layer `0`);
`isQueue_initialize` installs the invariant once the worker's inbox exists.

## Guarantees and traces

`guar_isQueue`, `guar_isQueueInit`: the queue guarantees what its lock does
(`aliveFairLockTrSpec`); `release_progress`: every `enqueue` or `dequeue` that takes
the lock eventually releases it.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Queue

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock (TicketLockG TicketLockName isFairLock isFairLockAlive
  lockToken aliveFairLockTrSpec ownAlive ownLayer vLock releaseProgress)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The program -/

/-- `λ _, let node := ref none; ((ref node, ref node), TicketLock.init ())` (the triple
`(hptr, tptr, lock)`, nested to the left). -/
def init : Val :=
  hl_val(λ _, let node := ref(none()); ((ref(node), ref(node)), v(&TicketLock.init) #()))

/-- `λ q x, acquire; let t := !tptr; let newt := ref none; t ← some (x, newt); tptr ← newt;
release`. -/
def enqueue : Val :=
  hl_val(λ q x,
    let lock := snd(q);
    v(&TicketLock.acquire) lock;
    let tptr := snd(fst(q));
    let t := !tptr;
    let newt := ref(none());
    t ← some((x, newt));
    tptr ← newt;
    v(&TicketLock.release) lock)

/-- `λ q, acquire; let h := !hptr; match !h with none => release; none
| some node => hptr ← snd node; free h; release; some (fst node)`. -/
def dequeue : Val :=
  hl_val(λ q,
    let lock := snd(q);
    v(&TicketLock.acquire) lock;
    let hptr := fst(fst(q));
    let h := !hptr;
    match !h with
    | none() => v(&TicketLock.release) lock; none()
    | some(node) => hptr ← snd(node); free(h); v(&TicketLock.release) lock; some(fst(node)))

/-- The empty cell. -/
abbrev vNone : Val := hl_val(none())

/-- The cell holding `x`, followed by the cell at `l`. -/
abbrev vCell (x : Val) (l : Loc) : Val := hl_val(some((&x, #l)))

/-- The queue `((hptr, tptr), lock)`. -/
abbrev vQueue (lhptr ltptr : Loc) (tl : Val) : Val := hl_val(((#lhptr, #ltptr), &tl))

/-- The namespaces of the queue and of its invariant. -/
def queueN : Namespace := nroot.@"queue"
def invN : Namespace := queueN.@"invariant"

/-! ## Ghost state -/

/-- The cameras of the queue: the list of the queued elements with their obligations, and the
worker's inbox. -/
class QueueG (GF : WorldSig) where
  [queueG : GhostVarG GF.G (List (Val × OblIds))]
  [dataG : GhostVarG GF.G OblId]

attribute [reducible, instance] QueueG.queueG QueueG.dataG

structure QueueName where
  /-- The ticket lock. -/
  tl : TicketLockName
  /-- The list of the queued elements. -/
  γq : GName
  /-- The worker's inbox. -/
  γd : GName

/-! ## Definitions -/

/-- The queue's invariant (rank one) is not above its lock (rank `s + 2`). -/
theorem rankEq_max_one_succ_succ {I : Type _} [Rank I] (s : I) :
    RankEq (Rank.max (Rank.succ Rank.zero) (Rank.succ (Rank.succ s))) (Rank.succ (Rank.succ s)) :=
  ⟨Rank.max_of_lt (Rank.succ_lt_succ_iff.mpr (Rank.lt_succ_iff.mpr (Rank.zero_le s)))⟩

attribute [local instance high] rankEq_max_one_succ_succ

section Defs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF]
  [FairChoices Idx]
  [QueueG GF]

/-- A share of the list of queued elements. -/
def qgQueue (γ : GName) (l : List (Val × OblIds)) (q : Qp) : IProp GF :=
  γ ↪VAR{.own q} l

instance qgQueue_hasRank (γ : GName) (l : List (Val × OblIds)) (q : Qp) :
    HasRank (qgQueue (GF := GF) γ l q) Rank.zero := by
  unfold qgQueue; infer_instance

/-- The worker owns its inbox, the obligation whose children are the obligations of the queued
elements: its name in the invariant and the right to discharge it. -/
def worker (γ : QueueName) (g : OblId) : IProp GF :=
  iprop((γ.γd ↪VAR{.own (1 : Qp).half} g) ∗ Obl.assigned g 1)

instance worker_hasRank (γ : QueueName) (g : OblId) :
    HasRank (worker (GF := GF) γ g) Rank.zero := by
  unfold worker; infer_instance

/-- The cells of the queue, from `lh` to `lt`, holding the elements `vs`. -/
def contents (φ : Val → OblIds → IProp GF) : List (Val × OblIds) → Loc → Loc → IProp GF
  | [], lh, lt => iprop(⌜lh = lt⌝ ∗ lh ↦ some vNone)
  | (v, B) :: vs, lh, lt => iprop(∃ l : Loc, lh ↦ some (vCell v l) ∗ φ v B ∗ contents φ vs l lt)

omit [InvGS GF] [InvDomain GF] [TicketLockG GF] [QueueG GF] in
/-- The cells have the rank `s` of the elements' resources. -/
theorem contents_hasRank (φ : Val → OblIds → IProp GF) {s : GF.I} [∀ v B, HasRank (φ v B) s]
    (vs : List (Val × OblIds)) (lh lt : Loc) : HasRank (contents φ vs lh lt) s := by
  induction vs generalizing lh with
  | nil =>
    rw [contents]
    exact HasRank.mono (r := Rank.zero) (Rank.zero_le s)
  | cons a vs ih =>
    obtain ⟨v, B⟩ := a
    rw [contents]
    infer_instance

attribute [instance] contents_hasRank

omit [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [TicketLockG GF] [QueueG GF] in
theorem contents_nil (φ : Val → OblIds → IProp GF) (lh lt : Loc) :
    contents φ [] lh lt ⊣⊢ iprop(⌜lh = lt⌝ ∗ lh ↦ some vNone) := by
  rw [contents]
  exact .rfl

omit [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [TicketLockG GF] [QueueG GF] in
theorem contents_cons (φ : Val → OblIds → IProp GF) (v : Val) (B : OblIds)
    (vs : List (Val × OblIds)) (lh lt : Loc) :
    contents φ ((v, B) :: vs) lh lt ⊣⊢
      iprop(∃ l : Loc, lh ↦ some (vCell v l) ∗ φ v B ∗ contents φ vs l lt) := by
  rw [contents]
  exact .rfl

/-- The invariant: the inbox `g` (at layer `ℓ`) has the obligations of the queued elements as
children, and the obligations of the `n`-th element have `n + 1` units of fuel at layer
`ℓ.succ`. -/
def queueInv (ℓ : Layer) (γq γd : GName) : IProp GF :=
  iprop(∃ (vs : List (Val × OblIds)) (g : OblId), qgQueue γq vs (1 : Qp).half ∗
    (γd ↪VAR{.own (1 : Qp).half} g) ∗ ⌜DisjointList (vs.map Prod.snd)⌝ ∗
    oblKids g (unionList (vs.map Prod.snd)) ∗ Wit.layer g ℓ ∗
    [∗list] n ↦ B ∈ vs.map Prod.snd, [∗set] b ∈ B, Obl.fuel b ℓ.succ ((n + 1 : Nat) : Measure))

instance queueInv_hasRank (ℓ : Layer) (γq γd : GName) :
    HasRank (queueInv (GF := GF) ℓ γq γd) Rank.zero := by
  unfold queueInv; infer_instance

/-- The resource of the lock: the pointers, the cells and the other half of the list. -/
def queueLock (φ : Val → OblIds → IProp GF) (γq : GName) (lhptr ltptr : Loc) : IProp GF :=
  iprop(∃ (lh lt : Loc) (vs : List (Val × OblIds)), lhptr ↦ some hl_val(#lh) ∗
    ltptr ↦ some hl_val(#lt) ∗ qgQueue γq vs (1 : Qp).half ∗ contents φ vs lh lt)

instance queueLock_hasRank (φ : Val → OblIds → IProp GF) {s : GF.I} [∀ v B, HasRank (φ v B) s]
    (γq : GName) (lhptr ltptr : Loc) : HasRank (queueLock φ γq lhptr ltptr) s := by
  unfold queueLock; infer_instance

/-- The queue `ql`: its invariant, and its lock, which is alive and at layer `0`. -/
def isQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → IProp GF) {s : GF.I}
    [∀ v B, HasRank (φ v B) s] : IProp GF :=
  iprop(∃ (lhptr ltptr : Loc) (tl : Val), ⌜ql = vQueue lhptr ltptr tl⌝ ∧
    inv invN (queueInv ℓ γ.γq γ.γd) ∗ (γ.tl ↪LOCK_AL{.discard}) ∗
    (γ.tl ↪LOCK_CF{.discard} 0) ∗ isFairLockAlive tl γ.tl (queueLock φ γ.γq lhptr ltptr))

instance isQueue_hasRank (ql : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → IProp GF)
    {s : GF.I} [∀ v B, HasRank (φ v B) s] :
    HasRank (isQueue ql γ ℓ φ) (Rank.succ (Rank.succ s)) := by
  unfold isQueue; infer_instance

/-- A queue whose invariant is not installed yet: this enables delayed initialization after
picking a worker thread. -/
def isQueueInit (ql : Val) (γ : QueueName) (φ : Val → OblIds → IProp GF) {s : GF.I}
    [∀ v B, HasRank (φ v B) s] : IProp GF :=
  iprop(∃ (lhptr ltptr : Loc) (tl : Val), ⌜ql = vQueue lhptr ltptr tl⌝ ∧
    qgQueue γ.γq [] (1 : Qp).half ∗ (γ.γd ↪VAR (0 : OblId)) ∗ (γ.tl ↪LOCK_AL{.discard}) ∗
    (γ.tl ↪LOCK_CF{.discard} 0) ∗ isFairLockAlive tl γ.tl (queueLock φ γ.γq lhptr ltptr))

instance isQueueInit_hasRank (ql : Val) (γ : QueueName) (φ : Val → OblIds → IProp GF)
    {s : GF.I} [∀ v B, HasRank (φ v B) s] :
    HasRank (isQueueInit ql γ φ) (Rank.succ (Rank.succ s)) := by
  unfold isQueueInit; infer_instance

/-- What `dequeue` gives back, by the shape of its result. The worker (`b = true`) gets a fresh
inbox `ng` and gives back its old inbox `wg`, now without children; a dequeued element comes with a
fresh container `g` of its obligations, a child of the thread. -/
def dequeueRes (m : Measure) (b : Bool) (wg : OblId) (i : ThreadId) (G : OblIds)
    (φ : Val → OblIds → IProp GF) (γ : QueueName) (ℓ : Layer) : Val → IProp GF
  | .injL (.lit .unit) =>
    if b then iprop(∃ ng : OblId, thKids i (G.insert ng) ∗ thCarriers i (G.insert ng) ∗
      ⌜ng ∉ G⌝ ∗ worker γ ng ∗ oblKids wg ∅ ∗ Obl.assigned wg 1 ∗ Obl.fuel ng ℓ m)
    else iprop(thKids i G ∗ thCarriers i G)
  | .injR v => iprop(∃ (g : OblId) (B : OblIds), φ v B ∗ oblKids g B ∗ Obl.assigned g 1 ∗
      Obl.fuel g ℓ m ∗ ⌜g ∉ G⌝ ∗
      if b then iprop(∃ ng : OblId, thKids i ((G.insert g).insert ng) ∗
        thCarriers i ((G.insert g).insert ng) ∗ ⌜ng ∉ G ∧ g ≠ ng⌝ ∗
        worker γ ng ∗ oblKids wg ∅ ∗ Obl.assigned wg 1 ∗ Obl.fuel ng ℓ m)
      else iprop(thKids i (G.insert g) ∗ thCarriers i (G.insert g)))
  | _ => iprop(False)

omit [InvGS GF] [InvDomain GF] [HeapGS GF] [TicketLockG GF] [FairChoices Idx] in
/-- The result of `dequeue` is `none` or `some v`. -/
theorem dequeueRes_cases (m : Measure) (b : Bool) (wg : OblId) (i : ThreadId) (G : OblIds)
    (φ : Val → OblIds → IProp GF) (γ : QueueName) (ℓ : Layer) (x : Val) :
    dequeueRes m b wg i G φ γ ℓ x ⊢ ⌜x = vNone ∨ ∃ v, x = .injR v⌝ := by
  match x with
  | .injL (.lit .unit) => exact pure_intro (.inl rfl)
  | .injR v => exact pure_intro (.inr ⟨v, rfl⟩)
  | .lit _ | .rec_ _ _ _ | .pair _ _ | .injL (.lit (.int _)) | .injL (.lit (.bool _))
  | .injL (.lit .poison) | .injL (.lit (.loc _)) | .injL (.rec_ _ _ _) | .injL (.pair _ _)
  | .injL (.injL _) | .injL (.injR _) => exact false_elim

omit [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF] [TicketLockG GF] [QueueG GF] in
/-- A big separating conjunction over a list of sets gives one over their union. -/
theorem bigSepL_bigSepS_unionList (L : List OblIds) (P : OblId → IProp GF) :
    ([∗list] B ∈ L, [∗set] b ∈ B, P b) ⊢ [∗set] b ∈ unionList L, P b := by
  induction L with
  | nil =>
    rw [unionList_nil]
    iintro -
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  | cons B L ih =>
    rw [unionList_cons]
    iintro H
    icases BigSepL.bigSepL_cons.mp $$ H with ⟨HB, HL⟩
    ihave HL := ih $$ HL
    iapply BigSepS.bigSepS_union_elim $$ HB HL

omit [InvGS GF] [InvDomain GF] [HeapGS GF] [TicketLockG GF] [QueueG GF] [FairChoices Idx] in
/-- The fuel of the elements behind the head, which move up one position: one unit each pays
for their move to a new inbox. -/
theorem queueFuels_shift (L : List OblIds) (ℓ : Layer) :
    ([∗list] n ↦ B ∈ L, [∗set] b ∈ B, Obl.fuel (GF := GF) b ℓ ((n + 1 + 1 : Nat) : Measure)) ⊢
      ([∗list] n ↦ B ∈ L, [∗set] b ∈ B, Obl.fuel b ℓ ((n + 1 : Nat) : Measure)) ∗
      ([∗list] B ∈ L, [∗set] b ∈ B, Obl.fuel b ℓ 1) :=
  (BigSepL.bigSepL_mono_of_forall fun {n _} =>
    (BigSepS.bigSepS_mono fun {b} _ =>
      (Obl.fuel_add_nat b ℓ (m₁ := n + 1) (m₂ := 1) rfl).mp).trans
      BigSepS.bigSepS_sep.mp).trans BigSepL.bigSepL_sep_eqv.mp

instance isQueue_persistent (ql : Val) (γ : QueueName) (ℓ : Layer)
    (φ : Val → OblIds → IProp GF) {s : GF.I} [∀ v B, HasRank (φ v B) s] :
    Persistent (isQueue ql γ ℓ φ) := by
  unfold isQueue; infer_instance

variable [FullDomain GF]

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

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF]
  [FairChoices Idx]
  [QueueG GF]
variable [FullDomain GF]

/-- Creating a queue whose element predicate `φ ql` may depend on the queue `ql`. -/
theorem init_spec : ∃ μ : Measure, ∀ (φ : Val → Val → OblIds → IProp GF) {s : GF.I}
    [∀ ql v B, HasRank (φ ql v B) s] (i : ThreadId) (G : OblIds) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) }}}
        hl(v(&init) #()) @ i
      l{{{ (ql : Val) (γ : QueueName), RET ql; threadExpr i C hl(&ql) ∗
        thCarriers i G ∗ isQueueInit ql γ (φ ql) }}} := by
  obtain ⟨μi, hi⟩ := TicketLock.init_spec (GF := GF)
  refine ⟨20 + μi, ?_⟩
  intro φ s _ i G C
  iintro %Φ !> ⟨HT, HG, HF⟩ HΦ
  icases (Obl.fuel_add_set G 0 20 μi).mp $$ HF with ⟨HF, Fi⟩
  ihave HF := Obl.fuels_init G 20 0 $$ HF
  unfold init
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(allocn(#1, v(none()))) HT
  icases Obl.fuels_add 1 17 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_alloc (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %node ⟨HT, ⟨HG, -⟩, Hnode, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock.init) #()) HT
  iapply hi 0 i G ⊤ _ $$ [HT HG Fi]
  · iframe
  iintro %tl %γl ⟨HT, HG, AL, CF, Hmk⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  imod TicketLock.lock_alive_persist γl _ $$ AL with #AL
  imod TicketLock.lock_config_persist γl _ 0 $$ CF with #CF
  lwp_bind hl(allocn(#1, #node)) HT
  icases Obl.fuels_add 1 14 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_alloc (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %ltptr ⟨HT, ⟨HG, -⟩, Hlt, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_bind hl(allocn(#1, #node)) HT
  icases Obl.fuels_add 1 13 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_alloc (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %lhptr ⟨HT, ⟨HG, -⟩, Hlh, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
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
  imod TicketLock.isFairLock_register_alive ⊤ tl γl _ (fun _ _ => CoPset.mem_full) $$ IFL AL
    with #IFLA
  iapply lwp_value'
  iapply HΦ $$ %(vQueue lhptr ltptr tl) %⟨γl, γq, γd⟩
  iframe HT HG
  unfold isQueueInit qgQueue
  iexists lhptr, ltptr, tl
  isplitr
  · ipureintro
    rfl
  iframe Q Gd AL CF IFLA

omit [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [TicketLockG GF] [QueueG GF] [FullDomain GF] in
/-- The last cell of the queue, and the cells with one more element once it is filled. -/
theorem contents_enqueue (φ : Val → OblIds → IProp GF) (vs : List (Val × OblIds)) (lh lt : Loc) :
    contents φ vs lh lt ⊢ lt ↦ some vNone ∗
      (∀ (v : Val) (B : OblIds) (l : Loc), lt ↦ some (vCell v l) -∗ φ v B -∗ l ↦ some vNone -∗
        contents φ (vs ++ [(v, B)]) lh l) := by
  induction vs generalizing lh with
  | nil =>
    unfold contents
    iintro ⟨%h, Hlh⟩
    subst h
    iframe Hlh
    iintro %v %B %l Hlt Hφ Hl
    simp only [List.nil_append]
    unfold contents
    iexists l
    iframe Hlt Hφ Hl
    ipureintro
    rfl
  | cons a vs ih =>
    obtain ⟨v, B⟩ := a
    unfold contents
    iintro ⟨%l, Hlh, Hφ, HC⟩
    icases ih l $$ HC with ⟨Hlt, Hacc⟩
    iframe Hlt
    iintro %v' %B' %l' Hlt Hφ' Hl'
    simp only [List.cons_append]
    unfold contents
    iexists l
    iframe Hlh Hφ
    iapply Hacc $$ Hlt Hφ' Hl'

/-- Enqueuing `x` with its obligations `B`: they move from their parent `p` into the worker's
inbox, each paying one unit of fuel at layer `ℓ.succ.succ`, which leaves room for one move per
element ahead. -/
theorem enqueue_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (p : Parent)
    (K B : OblIds) (φ : Val → OblIds → IProp GF) {s : GF.I} [∀ v B, HasRank (φ v B) s]
    (γ : QueueName) (ℓ : Layer) (ql x : Val) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&enqueue) v(&ql) v(&x)) ∗ thKids i G ∗
          thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
          ([∗set] b ∈ B, Obl.fuel b ℓ.succ.succ 1) ∗ φ x B ∗ isQueue ql γ ℓ φ }}}
        hl(v(&enqueue) v(&ql) v(&x)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ B) }}} := by
  obtain ⟨μa, ha⟩ := TicketLock.acquire_spec (GF := GF)
  obtain ⟨μr, hr⟩ := TicketLock.release_spec (GF := GF)
  refine ⟨100 + μa + μr, ?_⟩
  intro i G p K B φ s _ γ ℓ ql x C
  rw [Ordinals.Ordinal.one_eq_succ_zero]
  iintro %Φ !> ⟨HT, HKi, HG, HF, HK, %hBK, HFB, Hφ, #IQ⟩ HΦ
  icases (Obl.fuel_add_set G _ (100 + μa) μr).mp $$ HF with ⟨HF, Fr⟩
  icases (Obl.fuel_add_set G _ 100 μa).mp $$ HF with ⟨HF, Fa⟩
  ihave HF := Obl.fuels_init G 100 _ $$ HF
  unfold isQueue
  icases IQ with ⟨%lhptr, %ltptr, %tl, %hql, #IQ, #AL, #CF, #IFLA⟩
  subst hql
  ihave #IFL := TicketLock.isFairLockAlive_isFairLock _ _ _ $$ IFLA
  unfold enqueue
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  -- Take the lock: the unlock obligation `κu` gets fuel for the critical section and release.
  lwp_bind hl(v(&TicketLock.acquire) v(&tl)) HT
  iapply ha (((94 : Nat) : Measure) + μr) i G tl γ.tl .discard .discard 0
    (queueLock φ γ.γq lhptr ltptr) ⊤ (fun _ _ => CoPset.mem_full) _ $$ [HT HKi HG Fa]
  · iframe HT HKi HG Fa AL CF IFL
  iintro %κu ⟨HT, %hκu, HKi, HG, Kκ, Fκ, -, -, LT, HR⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  icases (Obl.fuel_add κu 0 _ _).mp $$ Fκ with ⟨Fκ, Fκr⟩
  ihave HF := Obl.fuels_insert G κu 0 _ $$ Fκ HF
  unfold queueLock
  icases HR with ⟨%lh, %lt, %vs, Plh, Plt, Q, QC⟩
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(!#ltptr) HT
  icases Obl.fuels_add 1 87 _ $$ HF with ⟨HF1, HF⟩
  iapply lwp_load (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Plt]
  · iframe HT Plt
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Plt⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(allocn(#1, v(none()))) HT
  icases Obl.fuels_add 1 83 _ $$ HF with ⟨HF1, HF⟩
  iapply lwp_alloc (G := G.insert κu) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %newt ⟨HT, ⟨HG, -⟩, Pnewt, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  -- The physical enqueue.
  icases contents_enqueue φ vs lh lt $$ QC with ⟨Plt', QC⟩
  lwp_bind hl(#lt ← v(injr((&x, #newt)))) HT
  icases Obl.fuels_add 1 78 _ $$ HF with ⟨HF1, HF⟩
  iapply lwp_store (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Plt']
  · iframe HT Plt'
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Plt'⟩
  ihave QC := QC $$ %x %B %newt Plt' Hφ Pnewt
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(#ltptr ← #newt) HT
  icases Obl.fuels_add 1 75 _ $$ HF with ⟨HF1, HF⟩
  iapply lwp_store (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Plt]
  · iframe HT Plt
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Plt⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  -- The ghost enqueue, in the invariant: the obligations `B` move into the inbox, and the
  -- element gets `n + 1` units of fuel at layer `ℓ.succ` for its position `n`.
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
    imod Obl.fuel_extend_set B (Ordinals.Ordinal.lt_succ ℓ.succ) (1 + ℵ) $$ HFB with HFB
    icases (Obl.fuel_add_set B _ 1 ℵ).mp $$ HFB with ⟨HFB1, HFBq⟩
    imod Obl.move_obl_set (⊤ \ ↑invN) p g K _ B ℓ hBK $$ Wg HK Kg [HFB1] with ⟨%hdisB, HK, Kg⟩
    · iapply BigSepS.bigSepS_impl $$ HFB1
      imodintro
      iintro %b %_ Hb
      iexists ℓ.succ
      iframe Hb
      ipureintro
      exact Ordinals.Ordinal.lt_succ ℓ
    imod Obl.fuel_mono_set B ℓ.succ (μ₁ := (((vs.map Prod.snd).length + 1 : Nat) : Measure))
      (Ordinals.Ordinal.le_of_lt (Measure.rep_large_lt _ _ _)) $$ HFBq with HFBq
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
  -- Release, with the fuel of `G` (lowered to the lock's layer `0`) and of `κu`.
  imod Obl.fuel_layer_mono_set (ℓ₁ := 0) (ℓ₂ := Ordinals.Ordinal.succ 0) G μr
    (Ordinals.Ordinal.zero_le _) $$ Fr with Fr
  ihave Fr := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 μr) hκu).mpr $$ [Fκr Fr]
  · iframe Fκr Fr
  iapply hr i (G.insert κu) tl γ.tl .discard (queueLock φ γ.γq lhptr ltptr) κu ⊤
    (fun _ _ => CoPset.mem_full) C $$ [HT HKi HG Fr Kκ LT Plh Plt Q QC]
  · unfold queueLock
    iframe HT HKi HG Fr Kκ LT AL IFL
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

/-- Dequeuing. The worker (`b = true`, with its inbox `wg`) gets a fresh inbox `ng` (with fuel
`m`), into which the obligations of the remaining elements move, and gets back `wg` without
children; a dequeued element's obligations move into a fresh container `g` (with fuel `m`)
below the thread. -/
theorem dequeue_spec : ∃ μ : Measure, ∀ (m : Measure) (b : Bool) (wg : OblId)
    (i : ThreadId) (G : OblIds) (φ : Val → OblIds → IProp GF) {s : GF.I}
    [∀ v B, HasRank (φ v B) s] (γ : QueueName) (ℓ : Layer) (ql : Val) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&dequeue) v(&ql)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ (if b then worker γ wg else iprop(True)) ∗
          isQueue ql γ ℓ φ }}}
        hl(v(&dequeue) v(&ql)) @ i
      l{{{ (x : Val), RET x; threadExpr i C hl(&x) ∗
        dequeueRes m b wg i G φ γ ℓ x }}} := by
  obtain ⟨μa, ha⟩ := TicketLock.acquire_spec (GF := GF)
  obtain ⟨μr, hr⟩ := TicketLock.release_spec (GF := GF)
  refine ⟨100 + μa + μr, ?_⟩
  intro m b wg i G φ s _ γ ℓ ql C
  rw [Ordinals.Ordinal.one_eq_succ_zero]
  iintro %Φ !> ⟨HT, HK, HG, HF, HW, #IQ⟩ HΦ
  icases (Obl.fuel_add_set G _ (100 + μa) μr).mp $$ HF with ⟨HF, Fr⟩
  icases (Obl.fuel_add_set G _ 100 μa).mp $$ HF with ⟨HF, Fa⟩
  ihave HF := Obl.fuels_init G 100 _ $$ HF
  imod Obl.fuel_layer_mono_set (ℓ₁ := 0) (ℓ₂ := Ordinals.Ordinal.succ 0) G μr
    (Ordinals.Ordinal.zero_le _) $$ Fr with Fr
  unfold isQueue
  icases IQ with ⟨%lhptr, %ltptr, %tl, %hql, #IQ, #AL, #CF, #IFLA⟩
  subst hql
  ihave #IFL := TicketLock.isFairLockAlive_isFairLock _ _ _ $$ IFLA
  unfold dequeue
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  -- Take the lock: the unlock obligation `κu` gets fuel for the critical section and release.
  lwp_bind hl(v(&TicketLock.acquire) v(&tl)) HT
  iapply ha (((96 : Nat) : Measure) + μr) i G tl γ.tl .discard .discard 0
    (queueLock φ γ.γq lhptr ltptr) ⊤ (fun _ _ => CoPset.mem_full) _ $$ [HT HK HG Fa]
  · iframe HT HK HG Fa AL CF IFL
  iintro %κu ⟨HT, %hκu, HK, HG, Kκ, Fκ, -, -, LT, HR⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  icases (Obl.fuel_add κu 0 _ _).mp $$ Fκ with ⟨Fκ, Fκr⟩
  ihave HF := Obl.fuels_insert G κu 0 _ $$ Fκ HF
  ihave Fr := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 μr) hκu).mpr $$ [Fκr Fr]
  · iframe Fκr Fr
  unfold queueLock
  icases HR with ⟨%lh, %lt, %vs, Plh, Plt, Q, QC⟩
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(!#lhptr) HT
  icases Obl.fuels_add 1 89 _ $$ HF with ⟨HF1, HF⟩
  iapply lwp_load (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Plh]
  · iframe HT Plh
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Plh⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  cases vs with
  | nil =>
    icases (contents_nil φ lh lt).mp $$ QC with ⟨%hlt, Pl⟩
    subst hlt
    lwp_bind hl(!#lh) HT
    icases Obl.fuels_add 1 86 _ $$ HF with ⟨HF1, HF⟩
    iapply lwp_load (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Pl]
    · iframe HT Pl
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨HG, -⟩, Pl⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_bind hl(v(&TicketLock.release) v(&tl)) HT
    cases b with
    | false =>
      iapply hr i (G.insert κu) tl γ.tl .discard (queueLock φ γ.γq lhptr ltptr) κu ⊤
        (fun _ _ => CoPset.mem_full) _ $$ [HT HK HG Fr Kκ LT Plh Plt Q Pl]
      · unfold queueLock
        iframe HT HK HG Fr Kκ LT AL IFL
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
      ihave HF := Obl.fuels_subset (B := G) _
        (fun z hz => Std.ExtTreeSet.mem_insert.mpr (.inr hz)) $$ HF
      lwp_step HT HG HF
      lwp_step HT HG HF
      lwp_expr_simp
      lwp_step HT HG HF
      iapply lwp_value'
      iapply HΦ
      iframe HT
      simp only [dequeueRes, Bool.false_eq_true, ite_false]
      iframe HK HG
    | true =>
      -- The worker renews its inbox: the old one `wg` has no children.
      simp only [↓reduceIte]
      unfold worker
      icases HW with ⟨Gw, Aw⟩
      ihave Hup : |={⊤}=>m (∃ ng : OblId, ⌜ng ∉ G.insert κu⌝ ∗
          thKids i ((G.insert κu).insert ng) ∗ thCarriers i ((G.insert κu).insert ng) ∗
          oblKids wg ∅ ∗ (γ.γd ↪VAR{.own (1 : Qp).half} ng) ∗ Obl.assigned ng 1 ∗
          Obl.fuel ng ℓ (m + ((83 : Nat) : Measure) + μr) ∗ qgQueue γ.γq [] (1 : Qp).half) $$
          [HK HG Gw Q]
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
        imod Obl.new (⊤ \ ↑invN) (.thread i) (G.insert κu) (G.insert κu) ℓ
          (m + ((83 : Nat) : Measure) + μr) $$ [] HK HG with
          ⟨%ng, %hng, HK, HG, Kng, Ang, Fng, #Wng⟩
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
        iframe HK HG Gw Ang Fng Q
        isplitr
        · ipureintro
          exact hng
        iapply Par.kids_congr _ $$ Kg
        intro z
        exact Iff.rfl
      imod Hup with ⟨%ng, %hng, HK, HG, Kwg, Gw, Ang, Fng, Q⟩
      icases (Obl.fuel_add ng ℓ _ μr).mp $$ Fng with ⟨Fng, Fngr⟩
      icases (Obl.fuel_add ng ℓ m _).mp $$ Fng with ⟨Fng, Fng83⟩
      ihave HF := Obl.fuels_insert (G.insert κu) ng ℓ _ $$ Fng83 HF
      imod Obl.fuel_layer_mono (ℓ₁ := 0) ng μr (Ordinals.Ordinal.zero_le ℓ) $$ Fngr with Fngr
      ihave Fr := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 μr) hng).mpr $$ [Fngr Fr]
      · iframe Fngr Fr
      iapply hr i ((G.insert κu).insert ng) tl γ.tl .discard (queueLock φ γ.γq lhptr ltptr)
        κu ⊤ (fun _ _ => CoPset.mem_full) _ $$ [HT HK HG Fr Kκ LT Plh Plt Q Pl]
      · unfold queueLock
        iframe HT HK HG Fr Kκ LT AL IFL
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
      ihave HF := Obl.fuels_subset (B := G.insert ng) _
        (fun z hz => by simp only [Std.ExtTreeSet.mem_insert] at hz ⊢; grind) $$ HF
      lwp_step HT HG HF
      lwp_step HT HG HF
      lwp_expr_simp
      lwp_step HT HG HF
      iapply lwp_value'
      iapply HΦ
      iframe HT
      simp only [dequeueRes, ↓reduceIte]
      iexists ng
      unfold worker
      iframe HK HG Gw Ang Kwg Aw Fng
      ipureintro
      intro h
      exact hng (Std.ExtTreeSet.mem_insert.mpr (.inr h))
  | cons a vs =>
    obtain ⟨v, B⟩ := a
    icases (contents_cons φ v B vs lh lt).mp $$ QC with ⟨%ln, Pl, Hφ, QC⟩
    lwp_bind hl(!#lh) HT
    icases Obl.fuels_add 1 86 _ $$ HF with ⟨HF1, HF⟩
    iapply lwp_load (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Pl]
    · iframe HT Pl
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨HG, -⟩, Pl⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_bind hl(#lhptr ← #ln) HT
    icases Obl.fuels_add 1 81 _ $$ HF with ⟨HF1, HF⟩
    iapply lwp_store (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Plh]
    · iframe HT Plh
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨HG, -⟩, Plh⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_bind hl(free(#lh)) HT
    icases Obl.fuels_add 1 78 _ $$ HF with ⟨HF1, HF⟩
    iapply lwp_free (G := G.insert κu) (R := ∅) $$ [HT HG HF1 Pl]
    · iframe HT Pl
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨HG, -⟩, -⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    -- The ghost dequeue, in the invariant: the obligations `B` of the head move from the inbox
    -- into a fresh container `g` below the thread, and the other elements move up one position
    -- (one unit of fuel each is left for a move to a new inbox).
    ihave Hup : |={⊤}=>m (∃ g : OblId, ⌜g ∉ G.insert κu⌝ ∗ thKids i ((G.insert κu).insert g) ∗
        thCarriers i ((G.insert κu).insert g) ∗
        oblKids g B ∗ Obl.assigned g 1 ∗ Obl.fuel g ℓ (m + ((76 : Nat) : Measure) + μr) ∗
        qgQueue γ.γq vs (1 : Qp).half ∗
        ([∗list] B' ∈ vs.map Prod.snd, [∗set] b ∈ B', Obl.fuel b ℓ.succ 1)) $$ [HK HG Q]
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
      imod Obl.new (⊤ \ ↑invN) (.thread i) (G.insert κu) (G.insert κu) ℓ
        (m + ((76 : Nat) : Measure) + μr) $$ [] HK HG with ⟨%g, %hg, HK, HG, Kg, Ag, Fg, #Wg⟩
      · iapply Par.le_thread
      simp only [List.map_cons, unionList_cons]
      icases BigSepL.bigSepL_cons.mp $$ Fq with ⟨FB, Fq⟩
      icases queueFuels_shift (vs.map Prod.snd) ℓ.succ $$ Fq with ⟨Fq, F1⟩
      imod Obl.move_obl_set (⊤ \ ↑invN) (.obl g0) g (B ∪ unionList (vs.map Prod.snd)) ∅ B ℓ
        LawfulSet.union_subset_left $$ Wg Kg0 Kg [FB] with ⟨-, Kg0, Kg⟩
      · iapply BigSepS.bigSepS_impl $$ FB
        imodintro
        iintro %b %_ Hb
        iexists ℓ.succ
        isplitr
        · ipureintro
          exact Ordinals.Ordinal.lt_succ ℓ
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
      iframe HK HG Ag Fg Q F1
      isplitr
      · ipureintro
        exact hg
      iapply Par.kids_congr _ $$ Kg
      intro z
      rw [LawfulSet.union_empty_right]
    imod Hup with ⟨%g, %hg, HK, HG, Kg, Ag, Fg, Q, F1⟩
    icases (Obl.fuel_add g ℓ _ μr).mp $$ Fg with ⟨Fg, Fgr⟩
    icases (Obl.fuel_add g ℓ m _).mp $$ Fg with ⟨Fg, Fg76⟩
    ihave HF := Obl.fuels_insert (G.insert κu) g ℓ _ $$ Fg76 HF
    imod Obl.fuel_layer_mono (ℓ₁ := 0) g μr (Ordinals.Ordinal.zero_le ℓ) $$ Fgr with Fgr
    ihave Fr := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 μr) hg).mpr $$ [Fgr Fr]
    · iframe Fgr Fr
    lwp_bind hl(v(&TicketLock.release) v(&tl)) HT
    cases b with
    | false =>
      iapply hr i ((G.insert κu).insert g) tl γ.tl .discard (queueLock φ γ.γq lhptr ltptr)
        κu ⊤ (fun _ _ => CoPset.mem_full) _ $$ [HT HK HG Fr Kκ LT Plh Plt Q QC]
      · unfold queueLock
        iframe HT HK HG Fr Kκ LT AL IFL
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
      ihave HF := Obl.fuels_subset (B := G.insert g) _
        (fun z hz => by simp only [Std.ExtTreeSet.mem_insert] at hz ⊢; grind) $$ HF
      lwp_step HT HG HF
      lwp_step HT HG HF
      lwp_expr_simp
      lwp_step HT HG HF
      lwp_expr_simp
      lwp_step HT HG HF
      iapply lwp_value'
      iapply HΦ
      iframe HT
      simp only [dequeueRes, Bool.false_eq_true, ↓reduceIte]
      iexists g, B
      iframe Hφ Kg Ag Fg HK HG
      ipureintro
      intro h
      exact hg (Std.ExtTreeSet.mem_insert.mpr (.inr h))
    | true =>
      -- The worker renews its inbox: the remaining elements move from `wg` to the new inbox
      -- `ng`, each paying one unit of fuel.
      simp only [↓reduceIte]
      unfold worker
      icases HW with ⟨Gw, Aw⟩
      ihave Hup : |={⊤}=>m (∃ ng : OblId, ⌜ng ∉ (G.insert κu).insert g⌝ ∗
          thKids i (((G.insert κu).insert g).insert ng) ∗
          thCarriers i (((G.insert κu).insert g).insert ng) ∗ oblKids wg ∅ ∗
          (γ.γd ↪VAR{.own (1 : Qp).half} ng) ∗ Obl.assigned ng 1 ∗
          Obl.fuel ng ℓ (m + ((76 : Nat) : Measure) + μr) ∗ qgQueue γ.γq vs (1 : Qp).half) $$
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
        imod Obl.new (⊤ \ ↑invN) (.thread i) ((G.insert κu).insert g) ((G.insert κu).insert g) ℓ
          (m + ((76 : Nat) : Measure) + μr) $$ [] HK HG with
          ⟨%ng, %hng, HK, HG, Kng, Ang, Fng, #Wng⟩
        · iapply Par.le_thread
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
            exact Ordinals.Ordinal.lt_succ ℓ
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
        iframe HK HG Gw Ang Fng Q
        isplitr
        · ipureintro
          exact hng
        iapply Par.kids_congr _ $$ Kg0
        intro z
        rw [LawfulSet.diff_all]
      imod Hup with ⟨%ng, %hng, HK, HG, Kwg, Gw, Ang, Fng, Q⟩
      icases (Obl.fuel_add ng ℓ _ μr).mp $$ Fng with ⟨Fng, Fngr⟩
      icases (Obl.fuel_add ng ℓ m _).mp $$ Fng with ⟨Fng, Fng76⟩
      ihave HF := Obl.fuels_insert ((G.insert κu).insert g) ng ℓ _ $$ Fng76 HF
      imod Obl.fuel_layer_mono (ℓ₁ := 0) ng μr (Ordinals.Ordinal.zero_le ℓ) $$ Fngr with Fngr
      ihave Fr := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 μr) hng).mpr $$ [Fngr Fr]
      · iframe Fngr Fr
      iapply hr i (((G.insert κu).insert g).insert ng) tl γ.tl .discard
        (queueLock φ γ.γq lhptr ltptr) κu ⊤ (fun _ _ => CoPset.mem_full) _ $$
        [HT HK HG Fr Kκ LT Plh Plt Q QC]
      · unfold queueLock
        iframe HT HK HG Fr Kκ LT AL IFL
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
      ihave HF := Obl.fuels_subset (B := (G.insert g).insert ng) _
        (fun z hz => by simp only [Std.ExtTreeSet.mem_insert] at hz ⊢; grind) $$ HF
      lwp_step HT HG HF
      lwp_step HT HG HF
      lwp_expr_simp
      lwp_step HT HG HF
      lwp_expr_simp
      lwp_step HT HG HF
      iapply lwp_value'
      iapply HΦ
      iframe HT
      simp only [dequeueRes, ↓reduceIte]
      iexists g, B
      iframe Hφ Kg Ag Fg
      isplitr
      · ipureintro
        intro h
        exact hg (Std.ExtTreeSet.mem_insert.mpr (.inr h))
      iexists ng
      unfold worker
      iframe HK HG Gw Ang Kwg Aw Fng
      ipureintro
      simp only [Std.ExtTreeSet.mem_insert] at hng
      grind

end Specs

/-! ## Temporal guarantees

The queue guarantees what its lock does: `queueInv` is ghost state, `queueLock` is the lock's
resource (whose guarantee the lock does not export), and `γ ↪LOCK_AL{.discard}` keeps the lock
from being deleted (`guar_isFairLockAlive`). -/

section Guarantee

/-- The guarantee of a queue: that of its alive lock. -/
def queueTrSpec (ql : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (lhptr : Loc) (ltptr : Loc) (tl : Val), ⌜ql = vQueue lhptr ltptr tl⌝ₜ ∧ₜ
    aliveFairLockTrSpec tl

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [TicketLockG GF]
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
  iapply TicketLock.guar_isFairLockAlive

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
  iapply TicketLock.guar_isFairLockAlive

end Guarantee

/-! ## Progress of the queue's lock, at the level of traces -/

/-- The queue's lock makes release progress (`releaseProgress`): every `enqueue` or `dequeue`
that takes the lock eventually releases it. -/
theorem release_progress (ql : Val) (τ : Trace (EventCfg Exp State Empty))
    (h : queueTrSpec ql τ) :
    ∃ lhptr ltptr next curr : Loc,
      ql = vQueue lhptr ltptr (vLock next curr) ∧ releaseProgress next curr τ := by
  obtain ⟨lhptr, ltptr, tl, rfl, htl⟩ := h
  obtain ⟨next, curr, rfl, hrp⟩ := TicketLock.aliveFairLock_releaseProgress tl τ htl
  exact ⟨lhptr, ltptr, next, curr, rfl, hrp⟩

end Lantana.HeapLang.Examples.Queue
