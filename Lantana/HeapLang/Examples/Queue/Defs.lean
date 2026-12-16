/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.GhostVar
public import Lantana.BaseLogic.Ranks
public import Lantana.Algebra.ListOfSets
public import Lantana.HeapLang.Examples.TicketLock

/-! # The queue: program, ghost state and invariants

The program (`init`, `enqueue`, `dequeue` on `((hptr, tptr), lock)`, a linked list of cells
`some (x, next)` ending with `none`), the ghost state (`QueueG`: the list `γq` of the elements and
their obligations, and the current inbox `γd`) and the invariants: `queueInv`, which holds the
inbox at layer `ℓ` with the obligations of the queued elements below it and their fuel, and
`queueLock`, the lock's resource (the two pointers, the cells `contents` and half of `γq`).
`queueInv` has rank zero; `isQueue` and `isQueueInit` have the rank `s + 2` of the lock, for
elements whose resources have rank `s`.

See `Lantana/HeapLang/Examples/Queue.lean` for an overview.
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
  [queueG : GhostVarG GF (List (Val × OblIds))]
  [dataG : GhostVarG GF OblId]

attribute [reducible, instance] QueueG.queueG QueueG.dataG

structure QueueName where
  /-- The ticket lock. -/
  tl : TicketLockName
  /-- The list of the queued elements. -/
  γq : GName
  /-- The worker's inbox. -/
  γd : GName

/-! ## Definitions -/

section Defs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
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

omit [InvGS GF] [TicketLockG GF] [QueueG GF] in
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

omit [InvGS GF] [ModelGS Idx GF] [TicketLockG GF] [QueueG GF] in
theorem contents_nil (φ : Val → OblIds → IProp GF) (lh lt : Loc) :
    contents φ [] lh lt ⊣⊢ iprop(⌜lh = lt⌝ ∗ lh ↦ some vNone) := by
  rw [contents]
  exact .rfl

omit [InvGS GF] [ModelGS Idx GF] [TicketLockG GF] [QueueG GF] in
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

omit [InvGS GF] [HeapGS GF] [TicketLockG GF] [FairChoices Idx] in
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

omit [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [TicketLockG GF] [QueueG GF] in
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

omit [InvGS GF] [HeapGS GF] [TicketLockG GF] [QueueG GF] [FairChoices Idx] in
/-- The fuel of the elements behind the head, which move up one position: one unit each pays
for their move to a new inbox. -/
theorem queueFuels_shift (L : List OblIds) (ℓ : Layer) :
    ([∗list] n ↦ B ∈ L, [∗set] b ∈ B,
        (Obl.fuel b ℓ ((n + 1 + 1 : Nat) : Measure) : IProp GF)) ⊢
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

/-- Installing the invariant once the worker's inbox `g` (at layer `ℓ`, without children)
exists. -/
theorem isQueue_initialize (E : CoPset) (ql : Val) (γ : QueueName) (ℓ : Layer)
    (φ : Val → OblIds → IProp GF) {s : GF.I} [∀ v B, HasRank (φ v B) s] (g : OblId) :
    isQueueInit ql γ φ ⊢ oblKids g ∅ -∗ Wit.layer g ℓ -∗ Obl.assigned g 1 -∗
      |={E}=> isQueue ql γ ℓ φ ∗ worker γ g := by
  unfold isQueueInit
  iintro ⟨%lhptr, %ltptr, %tl, %hq, Q, Gd, #AL, #CF, #IFL⟩ Kg #Wg Ag
  imod ghost_var_update g $$ Gd with Gd
  icases ghost_var_halves _ _ $$ Gd with ⟨Gd, Gd0⟩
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

end Lantana.HeapLang.Examples.Queue
