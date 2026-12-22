/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Printing
public import Lantana.HeapLang.TemporalLaws
public import Lantana.HeapLang.Lib.TicketLock.Invariant
public import Lantana.Lib.GhostVar
public import Lantana.Prelude.ListOfSets
public import NoStepIndex.ProofMode.Invariants
public import NoStepIndex.ProofMode.Codes

/-! # The queue: program, ghost state and invariant

The queue `((hptr, tptr), lock)` is a linked list of cells `some (x, next)` that ends with an
empty cell `none`: `hptr` points to the first cell and `tptr` to the empty one. `enqueue q x`
fills the empty cell with `x` and appends a new empty one, `dequeue q` takes out the first cell
(and returns `none` when the list is empty), both under the ticket lock, which cannot be deleted.

An element `x` comes with the set `K` of its obligations and the client's code `φ x K`. While `x`
is in the queue its obligations are children of the worker's inbox, an obligation that the worker
owns (`worker γ g`). The ghost state is two ghost variables, the list of the elements with their
obligations and the current inbox; the library asks the signature for each beside the lock's. The
invariant `queueInv` holds the inbox at the layer `ℓ`, with the obligations of the elements as its
children and their fuel; the lock protects `queueLock`, the two pointers, the cells `contents` and
the other half of the list. Both are codes. `contents` is by recursion on the list, and its laws
are stated on its meaning, which is what the lock gives back. The three changes of the invariant
that the specifications make (enqueuing, dequeuing, the worker's change of inbox) are updates of
their own, each from the lock's half of the list.

## Main statements
`contents_nil`, `contents_cons`, `contents_enqueue`, `queueInv`, `queueLock`, `queueFuels_shift`,
`queueInv_enqueue`, `queueInv_dequeue`, `queueInv_renew`, `worker`, `isQueue`, `isQueueInit`,
`isQueue_initialize`, `dequeueRes`, `dequeueRes_cases` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Queue
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock (TicketLockName TicketInfo IntMap isFairLockAlive)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp Lantana.Measure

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
  | (v, K) :: vs, lh, lt => code(∃ l : Loc, lh ↦ vCell v l ∗ φ v K ∗ contents φ vs l lt)

/-- No element: the first cell is the empty one. -/
theorem contents_nil (φ : Val → OblIds → S.Code) (lh lt : Loc) (G : S.Know) :
    (contents φ [] lh lt).pred G ⊣⊢ ⌜lh = lt⌝ ∗ lh ↦ vNone := by
  rw [contents]
  exact .rfl

/-- The first element `v` and its obligations `K`, at what its code means. -/
theorem contents_cons (φ : Val → OblIds → S.Code) {P : S.Know → S.iProp} (v : Val) (K : OblIds)
    [h : (φ v K).Means P] (vs : List (Val × OblIds)) (lh lt : Loc) (G : S.Know) :
    (contents φ ((v, K) :: vs) lh lt).pred G ⊣⊢
      ∃ l : Loc, lh ↦ vCell v l ∗ P G ∗ (contents φ vs l lt).pred G := by
  rw [contents, ← h.pred_eq]
  exact .rfl

/-- The empty cell, and the cells with one more element once it is filled and followed by a new
empty cell. -/
theorem contents_enqueue (φ : Val → OblIds → S.Code) {Φ : Val → OblIds → S.Know → S.iProp}
    [∀ v K, (φ v K).Means (Φ v K)] (vs : List (Val × OblIds)) (lh lt : Loc) (G : S.Know) :
    (contents φ vs lh lt).pred G ⊢ lt ↦ vNone ∗
      ∀ (v : Val) (K : OblIds) (l : Loc), lt ↦ vCell v l -∗ Φ v K G -∗ l ↦ vNone -∗
        (contents φ (vs ++ [(v, K)]) lh l).pred G := by
  induction vs generalizing lh with
  | nil =>
    iintro H
    icases (contents_nil φ lh lt G).1 $$ H with ⟨%h, Hlh⟩
    subst h
    iframe Hlh
    iintro %v %K %l Hlt Hφ Hl
    rw [List.nil_append]
    iapply (contents_cons φ v K [] lh l G).2
    iexists l
    iframe Hlt Hφ
    iapply (contents_nil φ l l G).2
    iframe Hl
    ipureintro
    rfl
  | cons a vs ih =>
    obtain ⟨v, K⟩ := a
    iintro H
    icases (contents_cons φ v K vs lh lt G).1 $$ H with ⟨%l, Hlh, Hφ, HC⟩
    icases ih l $$ HC with ⟨Hlt, Hacc⟩
    iframe Hlt
    iintro %v' %K' %l' Hlt Hφ' Hl'
    rw [List.cons_append]
    iapply (contents_cons φ v K (vs ++ [(v', K')]) lh l' G).2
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
    [∗list] n ↦ K ∈ vs.map Prod.snd, [∗set] b ∈ K, Obl.fuel b ℓ.succ ((n + 1 : Nat) : Measure))

/-- The resource of the lock: the two pointers, the cells and the other half of the list. -/
abbrev queueLock (φ : Val → OblIds → S.Code) (γq : GName) (lhptr ltptr : Loc) : S.Code :=
  code(∃ (lh lt : Loc) (vs : List (Val × OblIds)), lhptr ↦ hl_val(#lh) ∗ ltptr ↦ hl_val(#lt) ∗
    (γq ↪VAR{.own (Qp.half 1)} vs) ∗ contents φ vs lh lt)

end Invariant

/-- The fuel of the elements behind the first, which move up one position: one unit each pays
for their move to a new inbox. -/
theorem queueFuels_shift {S : Sig} (L : List OblIds) (ℓ : Layer) :
    ([∗list] n ↦ K ∈ L, [∗set] b ∈ K,
        (Obl.fuel b ℓ ((n + 1 + 1 : Nat) : Measure) : S.iProp)) ⊢
      ([∗list] n ↦ K ∈ L, [∗set] b ∈ K, Obl.fuel b ℓ ((n + 1 : Nat) : Measure)) ∗
      ([∗list] K ∈ L, [∗set] b ∈ K, Obl.fuel b ℓ 1) :=
  (BigSepL.bigSepL_mono_of_forall fun {n _} =>
    (BigSepS.bigSepS_mono fun {b} _ =>
      (Obl.fuel_add_nat b ℓ (m₁ := n + 1) (m₂ := 1) rfl).mp).trans
      BigSepS.bigSepS_sep.mp).trans BigSepL.bigSepL_sep_eqv.mp

/-! ## The invariant when the queue changes

The three changes of the invariant that the specifications make, each from the lock's half of the
list: enqueuing, dequeuing the first element, and the worker's change of inbox. -/

section Changes
variable {S : Sig} [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- Enqueuing `x`: its obligations `K` move from their parent `p` into the inbox, each paying one
unit of fuel at the layer `ℓ.succ.succ`, which gives it, at the last position, a unit of fuel at
the layer `ℓ.succ` for each move ahead of it. -/
theorem queueInv_enqueue {G : S.Know} {E : NSet Name} (ℓ : Layer) (γq γd : GName)
    (vs : List (Val × OblIds)) (x : Val) (p : Parent) (K' K : OblIds) (hK : K ⊆ K')
    (hE : ↑invN ⊆ E := by solve_ndisj) :
    inv invN (queueInv ℓ γq γd) ⊢ (γq ↪VAR{.own (Qp.half 1)} vs) -∗ Par.kids p K' -∗
      ([∗set] b ∈ K, Obl.fuel b ℓ.succ.succ 1) -∗
      |={E}=>m[G] (γq ↪VAR{.own (Qp.half 1)} (vs ++ [(x, K)])) ∗ Par.kids p (K' \ K) := by
  iintro #I Q HP HFK
  imod Sig.inv_acc (G := G) hE $$ I with ⟨⟨%vs0, %g, Q0, Gd, %hdis, Kg, #Wg, Fq⟩, Hclose⟩
  icombine Q Q0 gives %⟨-, h⟩
  subst h
  imod ghostVar_update_halves (vs ++ [(x, K)]) $$ [Q Q0] with ⟨Q, Q0⟩
  · iframe Q Q0
  imod Obl.fuel_extend_set K (Ordinal.lt_succ ℓ.succ) (1 + ℵ) $$ HFK with HFK
  icases (Obl.fuel_add_set K _ 1 ℵ).1 $$ HFK with ⟨HFK1, HFKq⟩
  imod Obl.move_obl_set (E \ ↑invN) p g K' _ K ℓ hK $$ Wg HP Kg [HFK1] with ⟨%hdisK, HP, Kg⟩
  · iapply BigSepS.bigSepS_impl $$ HFK1
    imodintro
    iintro %b %_ Hb
    iexists ℓ.succ
    iframe Hb
    ipureintro
    exact Ordinal.lt_succ ℓ
  imod Obl.fuel_mono_set K ℓ.succ (μ₁ := (((vs.map Prod.snd).length + 1 : Nat) : Measure))
    (Ordinal.le_of_lt (Measure.rep_embed_lt_rep_large _ _ _)) $$ HFKq with HFKq
  imod Hclose $$ [Q0 Gd Kg Fq HFKq] with -
  · iexists vs ++ [(x, K)], g
    iframe Q0 Gd Wg
    rw [List.map_append, unionList_append, List.map_singleton, unionList_singleton]
    isplitr
    · ipureintro
      refine disjointList_append_disjoint_iff.mpr ⟨hdis, disjointList_singleton K, ?_⟩
      rw [unionList_singleton]
      exact LawfulSet.disjoint_symm hdisK
    isplitl [Kg]
    · iapply Par.kids_congr _ $$ Kg
      intro z
      rw [LawfulSet.mem_union, LawfulSet.mem_union]
      exact Or.comm
    iapply BigSepL.bigSepL_snoc.mpr
    iframe Fq HFKq
  imodintro
  iframe Q HP

/-- Dequeuing the first element `v`: its obligations `K` move from the inbox into a new container
`g`, a child of the thread with the fuel `μ` at the layer `ℓ`, and the other elements move up one
position, which leaves each of them a unit of fuel at the layer `ℓ.succ` for a move to a new
inbox. -/
theorem queueInv_dequeue {G : S.Know} {E : NSet Name} (ℓ : Layer) (γq γd : GName) (v : Val)
    (K : OblIds) (vs : List (Val × OblIds)) (i : ThreadId) (D : OblIds) (μ : Measure)
    (hE : ↑invN ⊆ E := by solve_ndisj) :
    inv invN (queueInv ℓ γq γd) ⊢ (γq ↪VAR{.own (Qp.half 1)} ((v, K) :: vs)) -∗ thKids i D -∗
      thCarriers i D -∗
      |={E}=>m[G] ∃ g : OblId, ⌜g ∉ D⌝ ∗ thKids i (D.insert g) ∗ thCarriers i (D.insert g) ∗
        oblKids g K ∗ Obl.assigned g 1 ∗ Obl.fuel g ℓ μ ∗ (γq ↪VAR{.own (Qp.half 1)} vs) ∗
        [∗list] K' ∈ vs.map Prod.snd, [∗set] b ∈ K', Obl.fuel b ℓ.succ 1 := by
  iintro #I Q HK HD
  imod Sig.inv_acc (G := G) hE $$ I with ⟨⟨%vs0, %g0, Q0, Gd, %hdis, Kg0, #Wg0, Fq⟩, Hclose⟩
  icombine Q Q0 gives %⟨-, h⟩
  subst h
  obtain ⟨hdisK, hdis⟩ := disjointList_cons_iff.mp hdis
  imod ghostVar_update_halves vs $$ [Q Q0] with ⟨Q, Q0⟩
  · iframe Q Q0
  imod Obl.new (E \ ↑invN) (.thread i) D D ℓ μ $$ [] HK HD with
    ⟨%g, %hg, HK, HD, Kg, Ag, Fg, #Wg⟩
  · iapply Par.le_thread
  simp only [List.map_cons, unionList_cons]
  icases BigSepL.bigSepL_cons.mp $$ Fq with ⟨FK, Fq⟩
  icases queueFuels_shift (vs.map Prod.snd) ℓ.succ $$ Fq with ⟨Fq, F1⟩
  imod Obl.move_obl_set (E \ ↑invN) (.obl g0) g (K ∪ unionList (vs.map Prod.snd)) ∅ K ℓ
    LawfulSet.union_subset_left $$ Wg Kg0 Kg [FK] with ⟨-, Kg0, Kg⟩
  · iapply BigSepS.bigSepS_impl $$ FK
    imodintro
    iintro %b %_ Hb
    iexists ℓ.succ
    iframe Hb
    ipureintro
    exact Ordinal.lt_succ ℓ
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
      exact ⟨.inr h, fun hK => hdisK z ⟨hK, h⟩⟩
  imodintro
  iexists g
  iframe HK HD Ag Fg Q F1
  isplitr
  · ipureintro
    exact hg
  iapply Par.kids_congr _ $$ Kg
  intro z
  rw [LawfulSet.union_empty_right]

/-- The worker's change of inbox: the obligations of the elements move from its inbox `wg` into a
new inbox `ng`, a child of the thread with the fuel `μ` at the layer `ℓ`, each paying one unit of
fuel at the layer `ℓ.succ`; the worker gets back `wg` without children. -/
theorem queueInv_renew {G : S.Know} {E : NSet Name} (ℓ : Layer) (γq γd : GName)
    (vs : List (Val × OblIds)) (wg : OblId) (i : ThreadId) (D : OblIds) (μ : Measure)
    (hE : ↑invN ⊆ E := by solve_ndisj) :
    inv invN (queueInv ℓ γq γd) ⊢ (γq ↪VAR{.own (Qp.half 1)} vs) -∗
      (γd ↪VAR{.own (Qp.half 1)} wg) -∗ thKids i D -∗ thCarriers i D -∗
      ([∗list] K ∈ vs.map Prod.snd, [∗set] b ∈ K, Obl.fuel b ℓ.succ 1) -∗
      |={E}=>m[G] ∃ ng : OblId, ⌜ng ∉ D⌝ ∗ thKids i (D.insert ng) ∗ thCarriers i (D.insert ng) ∗
        oblKids wg ∅ ∗ (γd ↪VAR{.own (Qp.half 1)} ng) ∗ Obl.assigned ng 1 ∗ Obl.fuel ng ℓ μ ∗
        (γq ↪VAR{.own (Qp.half 1)} vs) := by
  iintro #I Q Gw HK HD F1
  imod Sig.inv_acc (G := G) hE $$ I with ⟨⟨%vs0, %g0, Q0, Gd, %hdis, Kg0, #Wg0, Fq⟩, Hclose⟩
  icombine Q Q0 gives %⟨-, h⟩
  subst h
  icombine Gw Gd gives %⟨-, h⟩
  subst h
  imod Obl.new (E \ ↑invN) (.thread i) D D ℓ μ $$ [] HK HD with
    ⟨%ng, %hng, HK, HD, Kng, Ang, Fng, #Wng⟩
  · iapply Par.le_thread
  ihave F1 := bigSepL_bigSepS_unionList (vs.map Prod.snd) (fun b => Obl.fuel b ℓ.succ 1) $$ F1
  imod Obl.move_obl_set (E \ ↑invN) (.obl wg) ng (unionList (vs.map Prod.snd)) ∅
    (unionList (vs.map Prod.snd)) ℓ LawfulSet.subset_refl $$ Wng Kg0 Kng [F1] with
    ⟨-, Kg0, Kng⟩
  · iapply BigSepS.bigSepS_impl $$ F1
    imodintro
    iintro %b %_ Hb
    iexists ℓ.succ
    iframe Hb
    ipureintro
    exact Ordinal.lt_succ ℓ
  imod ghostVar_update_halves ng $$ [Gw Gd] with ⟨Gw, Gd⟩
  · iframe Gw Gd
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
  iframe HK HD Gw Ang Fng Q
  isplitr
  · ipureintro
    exact hng
  iapply Par.kids_congr _ $$ Kg0
  intro z
  rw [LawfulSet.diff_all]

end Changes

/-! ## The handles -/

section Worker
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The worker owns its inbox `g`, the obligation whose children are the obligations of the
elements: half of the ghost variable that records it, and the right to discharge it. -/
def worker (γ : QueueName) (g : OblId) : S.iProp :=
  iprop((γ.γd ↪VAR{.own (Qp.half 1)} g) ∗ Obl.assigned g 1)

/-- The worker's handle is ghost state only. -/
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

/-- The handle is persistent. -/
instance isQueue_persistent (ql : Val) (γ : QueueName) (ℓ : Layer)
    (φ : Val → OblIds → S.Code) : Persistent (isQueue ql γ ℓ φ) := by
  unfold isQueue; infer_instance

/-- The handle has a code. -/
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

/-- A queue that is not installed yet has a code. -/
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
  | .injR v => iprop(∃ (g : OblId) (K : OblIds), P v K ∗ oblKids g K ∗ Obl.assigned g 1 ∗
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

end Lantana.HeapLang.Queue

end
