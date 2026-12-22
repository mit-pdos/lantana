/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock.Invariant
public import Lantana.Prelude.ListOfSets

/-! # The queue: program, ghost state and invariant

The queue `((hptr, tptr), lock)` is a linked list of cells `some (x, next)` that ends with an
empty cell `none`: `hptr` points to the first cell and `tptr` to the empty one. `enqueue q x`
fills the empty cell with `x` and appends a new empty one, `dequeue q` takes out the first cell
(and returns `none` when the list is empty), both under the ticket lock, which cannot be deleted.

An element `x` comes with the set `B` of its obligations and the client's code `φ x B`. While `x`
is in the queue its obligations are children of the worker's inbox, an obligation that the worker
owns (`worker γ g`). The ghost state is two ghost variables, the list of the elements with their
obligations and the current inbox; the library asks the signature for each beside the lock's. The
invariant `queueInv` holds the inbox at the layer `ℓ`, with the obligations of the elements as its
children and their fuel; the lock protects `queueLock`, the two pointers, the cells `contents` and
the other half of the list. Both are codes. `contents` is by recursion on the list, and its laws
are stated on its meaning, which is what the lock gives back.

## Main statements
`contents_nil`, `contents_cons`, `contents_enqueue`, `queueInv`, `queueLock`, `isQueue`,
`isQueueInit`, `worker`, `dequeueRes`, `dequeueRes_cases`, `queueFuels_shift`,
`isQueue_initialize` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Queue
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock (TicketLockName TicketInfo IntMap isFairLockAlive)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The programs -/

/-- `λ _, let node := ref none; ((ref node, ref node), TicketLock.init ())`: the queue
`((hptr, tptr), lock)`, nested to the left. -/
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

/-- The namespace of the queue. -/
abbrev queueN : Namespace := nroot.@"queue"

/-- The namespace of the queue's invariant. -/
abbrev invN : Namespace := queueN.@"invariant"

/-! ## The ghost state -/

/-- The ghost names of a queue. -/
structure QueueName where
  /-- The ticket lock. -/
  tl : TicketLockName
  /-- The list of the elements with their obligations. -/
  γq : GName
  /-- The worker's inbox. -/
  γd : GName

/-! ## The cells -/

section Contents
variable {S : Sig}

/-- The cells of the queue from `lh` to the empty cell `lt`, holding the elements `vs`, each with
its code. -/
def contents (φ : Val → OblIds → S.Code) : List (Val × OblIds) → Loc → Loc → S.Code
  | [], lh, lt => code(⌜lh = lt⌝ ∗ lh ↦ vNone)
  | (v, B) :: vs, lh, lt => code(∃ l : Loc, lh ↦ vCell v l ∗ φ v B ∗ contents φ vs l lt)

/-- No element: the first cell is the empty one. -/
theorem contents_nil (φ : Val → OblIds → S.Code) (lh lt : Loc) (G : S.Know) :
    (contents φ [] lh lt).pred G ⊣⊢ ⌜lh = lt⌝ ∗ lh ↦ vNone := by
  rw [contents]
  exact .rfl

/-- The first element `v` and its obligations `B`, at what its code means. -/
theorem contents_cons (φ : Val → OblIds → S.Code) {P : S.Know → S.iProp} (v : Val) (B : OblIds)
    [h : (φ v B).Means P] (vs : List (Val × OblIds)) (lh lt : Loc) (G : S.Know) :
    (contents φ ((v, B) :: vs) lh lt).pred G ⊣⊢
      ∃ l : Loc, lh ↦ vCell v l ∗ P G ∗ (contents φ vs l lt).pred G := by
  rw [contents, ← h.pred_eq]
  exact .rfl

/-- The empty cell, and the cells with one more element once it is filled and followed by a new
empty cell. -/
theorem contents_enqueue (φ : Val → OblIds → S.Code) {Φ : Val → OblIds → S.Know → S.iProp}
    [∀ v B, (φ v B).Means (Φ v B)] (vs : List (Val × OblIds)) (lh lt : Loc) (G : S.Know) :
    (contents φ vs lh lt).pred G ⊢ lt ↦ vNone ∗
      ∀ (v : Val) (B : OblIds) (l : Loc), lt ↦ vCell v l -∗ Φ v B G -∗ l ↦ vNone -∗
        (contents φ (vs ++ [(v, B)]) lh l).pred G := by
  induction vs generalizing lh with
  | nil =>
    iintro H
    icases (contents_nil φ lh lt G).1 $$ H with ⟨%h, Hlh⟩
    subst h
    iframe Hlh
    iintro %v %B %l Hlt Hφ Hl
    rw [List.nil_append]
    iapply (contents_cons φ v B [] lh l G).2
    iexists l
    iframe Hlt Hφ
    iapply (contents_nil φ l l G).2
    iframe Hl
    ipureintro
    rfl
  | cons a vs ih =>
    obtain ⟨v, B⟩ := a
    iintro H
    icases (contents_cons φ v B vs lh lt G).1 $$ H with ⟨%l, Hlh, Hφ, HC⟩
    icases ih l $$ HC with ⟨Hlt, Hacc⟩
    iframe Hlt
    iintro %v' %B' %l' Hlt Hφ' Hl'
    rw [List.cons_append]
    iapply (contents_cons φ v B (vs ++ [(v', B')]) lh l' G).2
    iexists l
    iframe Hlh Hφ
    iapply Hacc $$ Hlt Hφ' Hl'

end Contents

/-! ## The invariant and the lock's resource -/

section Invariant
variable {S : Sig} [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]

/-- The invariant: the inbox `g`, at the layer `ℓ`, has the obligations of the elements as its
children, and the obligations of the `n`-th element have `n + 1` units of fuel at the layer
`ℓ.succ`, one for each move to a new inbox before the element leaves. -/
abbrev queueInv [Component (GenMap (GhostVarR OblId)) S.Base] (ℓ : Layer) (γq γd : GName) :
    S.Code :=
  code(∃ (vs : List (Val × OblIds)) (g : OblId), (γq ↪VAR{.own (Qp.half 1)} vs) ∗
    (γd ↪VAR{.own (Qp.half 1)} g) ∗ ⌜DisjointList (vs.map Prod.snd)⌝ ∗
    oblKids g (unionList (vs.map Prod.snd)) ∗ Wit.layer g ℓ ∗
    [∗list] n ↦ B ∈ vs.map Prod.snd, [∗set] b ∈ B, Obl.fuel b ℓ.succ ((n + 1 : Nat) : Measure))

/-- The resource of the lock: the two pointers, the cells and the other half of the list. -/
abbrev queueLock (φ : Val → OblIds → S.Code) (γq : GName) (lhptr ltptr : Loc) : S.Code :=
  code(∃ (lh lt : Loc) (vs : List (Val × OblIds)), lhptr ↦ hl_val(#lh) ∗ ltptr ↦ hl_val(#lt) ∗
    (γq ↪VAR{.own (Qp.half 1)} vs) ∗ contents φ vs lh lt)

end Invariant

/-! ## The handles -/

section Worker
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The worker owns its inbox `g`, the obligation whose children are the obligations of the
elements: half of the ghost variable that records it, and the right to discharge it. -/
def worker (γ : QueueName) (g : OblId) : S.iProp :=
  iprop((γ.γd ↪VAR{.own (Qp.half 1)} g) ∗ Obl.assigned g 1)

instance worker_hasRank (γ : QueueName) (g : OblId) :
    HasRank (worker (S := S) γ g) Rank.zero := by
  unfold worker; infer_instance

end Worker

section Handles
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The queue `ql`, whose elements are in the family of codes `φ`: its invariant, and its lock,
which cannot be deleted, at the level `0`. -/
def isQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → S.Code) : S.iProp :=
  iprop(∃ (lhptr ltptr : Loc) (tl : Val), ⌜ql = vQueue lhptr ltptr tl⌝ ∗
    inv invN (queueInv ℓ γ.γq γ.γd) ∗ (γ.tl.γa ↪VAR{.discard} ()) ∗
    lockLevel γ.tl.γc .discard 0 ∗ isFairLockAlive tl γ.tl (queueLock φ γ.γq lhptr ltptr))

instance isQueue_persistent (ql : Val) (γ : QueueName) (ℓ : Layer)
    (φ : Val → OblIds → S.Code) : Persistent (isQueue ql γ ℓ φ) := by
  unfold isQueue; infer_instance

instance isQueue_hasCode (ql : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → S.Code) :
    HasCode S.level (isQueue ql γ ℓ φ) := by
  unfold isQueue; infer_instance

/-- A queue whose invariant is not installed yet, so that it is made before the worker's inbox:
the empty list and the inbox `0` in the ghost variables, which `isQueue_initialize` turns into
the invariant. -/
def isQueueInit (ql : Val) (γ : QueueName) (φ : Val → OblIds → S.Code) : S.iProp :=
  iprop(∃ (lhptr ltptr : Loc) (tl : Val), ⌜ql = vQueue lhptr ltptr tl⌝ ∗
    (γ.γq ↪VAR{.own (Qp.half 1)} ([] : List (Val × OblIds))) ∗
    (γ.γd ↪VAR (0 : OblId)) ∗ (γ.tl.γa ↪VAR{.discard} ()) ∗
    lockLevel γ.tl.γc .discard 0 ∗ isFairLockAlive tl γ.tl (queueLock φ γ.γq lhptr ltptr))

instance isQueueInit_hasCode (ql : Val) (γ : QueueName) (φ : Val → OblIds → S.Code) :
    HasCode S.level (isQueueInit ql γ φ) := by
  unfold isQueueInit; infer_instance

/-- Installing the invariant once the worker's inbox `g`, at the layer `ℓ` and without children,
exists. -/
theorem isQueue_initialize {G : S.Know} {E : NSet Name} (ql : Val) (γ : QueueName) (ℓ : Layer)
    (φ : Val → OblIds → S.Code) (g : OblId) :
    isQueueInit ql γ φ ⊢ oblKids g ∅ -∗ Wit.layer g ℓ -∗ Obl.assigned g 1 -∗
      |={E}=>m[G] isQueue ql γ ℓ φ ∗ worker γ g := by
  unfold isQueueInit
  iintro ⟨%lhptr, %ltptr, %tl, %hq, Q, Gd, #AL, #CF, #IFL⟩ Kg #Wg Ag
  imod ghostVar_update g $$ Gd with Gd
  icases ghostVar_halves $$ Gd with ⟨Gd, Gd0⟩
  imod Sig.inv_alloc (G := G) (E := E) invN (queueInv ℓ γ.γq γ.γd) $$ [Q Gd0 Kg] with #I
  · iexists [], g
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
  iframe I AL CF IFL
  ipureintro
  exact hq

end Handles

/-! ## What `dequeue` gives back -/

section Dequeue
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]

/-- What `dequeue` gives back, by the shape of its result, when the elements are `P` at the
caller's knowledge. The worker (`b = true`) gets a fresh inbox `ng` and gives back its old inbox
`wg`, now without children; a dequeued element comes with a fresh container `g` of its
obligations, a child of the thread. -/
def dequeueRes (m : Measure) (b : Bool) (wg : OblId) (i : ThreadId) (D : OblIds)
    (P : Val → OblIds → S.iProp) (γ : QueueName) (ℓ : Layer) : Val → S.iProp
  | .injL (.lit .unit) =>
    if b then iprop(∃ ng : OblId, thKids i (D.insert ng) ∗ thCarriers i (D.insert ng) ∗
      ⌜ng ∉ D⌝ ∗ worker γ ng ∗ oblKids wg ∅ ∗ Obl.assigned wg 1 ∗ Obl.fuel ng ℓ m)
    else iprop(thKids i D ∗ thCarriers i D)
  | .injR v => iprop(∃ (g : OblId) (B : OblIds), P v B ∗ oblKids g B ∗ Obl.assigned g 1 ∗
      Obl.fuel g ℓ m ∗ ⌜g ∉ D⌝ ∗
      if b then iprop(∃ ng : OblId, thKids i ((D.insert g).insert ng) ∗
        thCarriers i ((D.insert g).insert ng) ∗ ⌜ng ∉ D ∧ g ≠ ng⌝ ∗
        worker γ ng ∗ oblKids wg ∅ ∗ Obl.assigned wg 1 ∗ Obl.fuel ng ℓ m)
      else iprop(thKids i (D.insert g) ∗ thCarriers i (D.insert g)))
  | _ => iprop(False)

/-- The result of `dequeue` is `none` or `some v`. -/
theorem dequeueRes_cases (m : Measure) (b : Bool) (wg : OblId) (i : ThreadId) (D : OblIds)
    (P : Val → OblIds → S.iProp) (γ : QueueName) (ℓ : Layer) (x : Val) :
    dequeueRes m b wg i D P γ ℓ x ⊢ ⌜x = vNone ∨ ∃ v, x = .injR v⌝ := by
  match x with
  | .injL (.lit .unit) => exact pure_intro (.inl rfl)
  | .injR v => exact pure_intro (.inr ⟨v, rfl⟩)
  | .lit _ | .rec_ _ _ _ | .pair _ _ | .injL (.lit (.int _)) | .injL (.lit (.bool _))
  | .injL (.lit .poison) | .injL (.lit (.loc _)) | .injL (.rec_ _ _ _) | .injL (.pair _ _)
  | .injL (.injL _) | .injL (.injR _) => exact false_elim

end Dequeue

/-- The fuel of the elements behind the first, which move up one position: one unit each pays
for their move to a new inbox. -/
theorem queueFuels_shift {S : Sig} (L : List OblIds) (ℓ : Layer) :
    ([∗list] n ↦ B ∈ L, [∗set] b ∈ B,
        (Obl.fuel b ℓ ((n + 1 + 1 : Nat) : Measure) : S.iProp)) ⊢
      ([∗list] n ↦ B ∈ L, [∗set] b ∈ B, Obl.fuel b ℓ ((n + 1 : Nat) : Measure)) ∗
      ([∗list] B ∈ L, [∗set] b ∈ B, Obl.fuel b ℓ 1) :=
  (BigSepL.bigSepL_mono_of_forall fun {n _} =>
    (BigSepS.bigSepS_mono fun {b} _ =>
      (Obl.fuel_add_nat b ℓ (m₁ := n + 1) (m₂ := 1) rfl).mp).trans
      BigSepS.bigSepS_sep.mp).trans BigSepL.bigSepL_sep_eqv.mp

end Lantana.HeapLang.Queue

end
