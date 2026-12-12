module

public import NoStepIndex.Examples.ProgramLogic.Static.TaskQueueLockStatic

/-! # Handles of locks indexed by the protected proposition

A client lemma about a lock is stated per instance, against every interface that contains
`lockIface l P` (`Examples/ProgramLogic/Library/Lock.lean`), for an arbitrary proposition `P`. This file shows
that the same lemma is used however the instance was obtained, through handles in the style of
Iris's `is_lock γ l P`: persistent, indexed by `P` itself, created at run time.

* **The table handle** (`Examples/ProgramLogic/Static/LockStatic.lean`): `isLockAt γ Res l P := ∃ x, tok γ (l, x)
  ∗ ⌜Res x ⊣⊢ P⌝`, of rank zero, for the static lock library over a table `Res`. Its rules
  (`pwp_newLock_at`, `pwp_acquire_at`, `pwp_release_at`) never mention an entry of the table; at
  creation, `P` must be an entry up to equivalence (`InTable Res P`, found by instance search for
  tables built from `Table.ofLoc`, `Table.sum`, `Table.const`). The bridge `pwp_of_lock_at` is
  the generic bridge of a handle (`CallSpec.handle`, `CallSpec.gwp_of_handle`,
  `ProgramLogic/Judgment/Licence.lean`).
* **The direct handle** (here): the invariant `isLock s N l P` of a lock of rank `s` below the
  level `b` of the code that uses it, created at run time by any code at `b` for an arbitrary `P`
  of rank `s`. It removes the per-instance interface in the same shape as the table handle
  (`pwp_of_isLock`), by linking the lock in place with the client's interface `J` as the residual
  interface (`CallSpec.pwp_link_residual_names`, `ProgramLogic/Judgment/Implements.lean`), for every `J` that
  frames persistent propositions and *keeps the names of the lock* (`Iface.KeepsNames`): its
  callbacks at a mask that contains the lock's names are at such masks. First-order interfaces do
  (an instance), and the queue library of rank `r` does for names below `r` (`keepsNames_queueLib`).

The propositions are `QProp I B GF` (`Examples/ProgramLogic/Library/TaskQueueCode.lean`) over any
base `B` that has a heap and tokens (`TokenIn Val B`). The closed-world statements fix the base
`QBase`.

## What is shown

* `pwp_of_isLock`, `keepsNames_queueLib`.
* **One client lemma, three ways to obtain the instance.** The critical section `critV` (acquire,
  run `f #()`, release), specified once per instance (`crit_spec`), is used unchanged with a table
  handle (`crit_at`, by `pwp_of_lock_at`), with a direct handle (`crit_isLock`, by
  `pwp_of_isLock`, for any `P` with a rank and any `J` that keeps the names), and per instance at a
  link (`crit_linked`, by `CallSpec.pwpAt_link`). With a direct handle the lock is also created at
  run time (`newCrit_spec`), for instance by a task of the queue library (the `example` after it).
* **A lock at the rank of the queue whose resource holds judgments of the level of the code that
  uses it, created at run time.** The resource of a slot `c`, `slotRes r γq c := ∃ f a, c ↦ (f, a) ∗
  taskWp r (queueLibIface r γq) f a`, has the rank `r` of the queue; the table is
  `slotTab r γq := Table.ofLoc (slotRes r γq)`. The task `maker` creates, each time it runs, a cell
  and a lock protecting its slot, gives the lock's handle to two tasks `swap` that it puts into the
  queue, and puts itself again: the number of locks is unbounded and not known at linking. `swap`
  takes the stored task out under the lock, puts `noop` back and puts the task into the queue,
  raised from the queue library to the ambient interface (`pwp_sub_iface`). One client proof
  (`mainSlot_spec`, against `qlLibIface r γq γl Res`) uses only `pwp_init`, `pwp_put_tok`,
  `pwp_newLock_at`, `pwp_acquire_at` and `pwp_release_at`; no entry of the table is named and the
  table is not unfolded: the proof is generic in the table, under `[∀ c, InTable Res (slotRes r γq
  c)]`. `maker` is by coinduction (`makerHyp_pwp`, `maker_spec`). `mainSlot_safe`: from the empty
  heap, at the base `QBase`, no thread of any reachable configuration is stuck (`qlLib_closed` with
  the lock library at the rank `1` of the queue, at the level `3`). No direct handle can do this:
  the resource has the rank `r` of the code that uses the lock, and `isLock` needs a rank below the
  level.
* **Tables compose.** `bothTab r γq := Table.sum (Table.ofLoc counterRes) (slotTab r γq)`: both
  kinds of resource are entries by instance search, the sum has the rank `r` (the maximum of `0`
  and `r`, computed by `RankEq`) and the lock library over it preserves fitting at `r` (an
  `example`); `mainSlot_spec` holds at the sum as it is. A program with both kinds of lock
  (`mainBothV`: the slots of `maker`, and a counter with a lock created by `pwp_newLock_at` at
  `counterRes c`, incremented by the per-instance task `incr_taskWp` of
  `Examples/ProgramLogic/Compose/TaskQueueLock.lean` through `pwp_of_lock_at`): `mainBoth_spec`, `mainBoth_safe`.

## What is not shown

* **`pwp_of_isLock` for every composable `J`.** With `[J.Composable]` alone the statement is not
  derivable in general: an operation of `J` may hand a callback over at a mask without
  the lock's names, and the callback may call `acquire` there, where the lock invariant cannot be
  opened. The statement here adds `[J.PersFrame]` and `[J.KeepsNames (nspace s N)]`.
* **Resources that are not entries of a table.** `isLockAt` hides the entry, not the table: the
  resource must be equivalent to an entry of a table fixed when the development is written. The
  slots work because the resource is determined by first-order data (the location `c`), with the
  higher-order part (the task) quantified inside the entry. A proposition handed over at run time
  by a higher-order client has no entry (see the saved propositions sketched in
  `Examples/ProgramLogic/Static/LockStatic.lean`).
* **A task under a lock that uses the locks of the same table.** The task in a slot is specified
  against the queue library alone: the table cannot mention the interface of the lock library over
  itself (the definition would be circular). A stored task may use the locks of another library,
  over another table.
* As elsewhere: safety only; nothing says which task `swap` takes (here always `noop`, though the
  proof is for any stored task).

## What was awkward

* **The rules do not determine the library from the goal.** `iapply pwp_acquire_at` needs
  `(γ := γl) (Res := Res) (P := ...)`: the instance `[Iface.Sub (lockLibIface γ Res) J]` is searched
  before the handle in the premise fixes `γ` and `Res`. Likewise the per-instance lemma needs
  `(P := P)` (`crit_spec`), and the task lemmas the registry of the queue.
* **`rw` of a resource definition in a proof-mode goal rewrites the hypotheses too**, including the
  index of a lock's handle (`isLockAt … (slotRes r γq c)`), which then no longer matches the rule.
  The resource gets an introduction and an elimination lemma (`slotRes_intro`, `slotRes_elim`).
* **Instance search gives up on `Iface.Composable` for a union of three call-specification
  interfaces** (`lockIface l (counterRes c) ∪ qlLibIface r γq γl Res`): the instance term exceeds
  `synthInstance.maxSize` (128). It is given by hand (`Iface.composable_union`) in `mainBoth_spec`.
* **The rank of the table is an output of instance search.** The slot's resource is a `def`, so
  it has its own instance (`hasRank_slotRes`, the rank of its unfolding, with the task ranked by
  `TaskQueue.hasRank_taskWp`), from which `Table.hasRank_ofLoc` gives the table, and so the lock
  library, the rank `r`; the closed theorems take `rl := r`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace LockHandle
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QProp Cfg QIface acquireV releaseV putV initV noopV queueCalls_spec taskWp
  noop_taskWp)
open TaskQueueStatic (queueLib_spec queueLibIface pwp_init pwp_put_tok)
open Lock (newLockV incrV lockCalls lockIface isLock newLock_spec isLock_alloc
  pwp_acquire pwp_release counterRes)
open LockStatic
open TaskQueueLockStatic (qlLibIface qlLib_closed)

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## The direct handle: a lock below the level of its client -/

section Direct

variable [LabelGS I B GF U] {s b : I} {N : Name → Prop} {l : Val} {P : QProp I B GF} [HasRank P s]
  {J : QIface I B GF} {E : NSet (IName I)} {e : Exp} {Φ : Val → QProp I B GF}

omit [TokenIn Val B] in
/-- **The direct handle eliminates the per-instance interface.** Given the invariant handle of a
lock of rank `s` below the level `b`, a judgment at `b` against the interface of the lock joined
with an interface `J` is one against `J`, at a mask that contains the lock's names: the lock is
linked in place (`Lock.implements`, `CallSpec.pwp_link_residual_names`), in the client's own
world (the names of the lock are in `cut b`). `J` must frame persistent propositions (the handle
enters the continuations of its operations) and keep the names of the lock (its callbacks may call
the lock, whose invariant is opened at their masks). -/
theorem pwp_of_isLock [J.Composable] [J.PersFrame] [J.KeepsNames (nspace s N)] (h : s < b)
    (hE : NSet.Subset (nspace s N) E) :
    isLock s N l P ∗ pwpAt b (lockIface l P ∪ J) ⊥ E e Φ ⊢ pwpAt b J ⊥ E e Φ := by
  have hS : NSet.union (cut b) (nspace s N) = cut b :=
    NSet.ext fun k => ⟨fun hk => hk.elim id (nspace_subset_cut h k), Or.inl⟩
  have key := CallSpec.pwp_link_residual_names (C := lockCalls l P) (J := J) (S := cut b)
    (d := dec LabelGS.interp) (e := e) (Φ := Φ)
    (Lock.implements (D := LabelGS.interp) (N := N) (nspace s N) (isLock s N l P) inferInstance
      (NSet.Subset.refl _) .rfl) hE
  rw [hS] at key
  exact key

end Direct

omit [HeapIn Loc (Option Val) B] in
/-- The interface of the queue library of rank `r` keeps every set of names below `r`: the task
handed to `put` is at the mask `cut r`. -/
theorem keepsNames_queueLib {r : I} {γ : Nat} {T : NSet (IName I)} (h : NSet.Subset T (cut r)) :
    (queueLibIface (B := B) (GF := GF) r γ).KeepsNames T :=
  CallSpec.keepsNames_iface_of fun W E e Q _ => by
    rw [queueLib_spec, queueLib_spec]
    refine or_mono (CallSpec.FirstOrder.indep _ _ _ _ _)
      (exists_mono fun q => sep_mono_right ?_)
    rw [queueCalls_spec, queueCalls_spec]
    refine or_mono (exists_mono fun f => exists_mono fun a =>
      sep_mono_right (sep_mono_left ?_)) .rfl
    exact (sep_emp.2.trans (sep_mono_right (pure_intro h))).trans sep_comm.1

/-! ## One client lemma, three ways to obtain the instance -/

/-- A critical section: on the pair `(l, f)`, acquire the lock `l`, run `f #()`, release `l`. -/
def critV : Val :=
  hl_val(λ p, v(&acquireV) (fst(p)); snd(p) #(); v(&releaseV) (fst(p)))

section Crit

variable {S : NSet (IName I)} {d : Label I B GF U → QProp I B GF} {J : QIface I B GF}
  {X : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {l f : Val} {P : QProp I B GF}

omit [TokenIn Val B] in
/-- **The client lemma, per instance.** Against every interface that contains the
interface of the lock `l` protecting `P`, over every domain, at every mask and every hypothesis:
a critical section whose body, given `P`, gives `P` back. -/
theorem crit_spec [Iface.Sub (lockIface l P) J] :
    (P -∗ pwp S d J ⊥ E hl(v(&f) #()) (fun _ => P)) ⊢
      pwp S d J X E hl(v(&critV) v((&l, &f))) (fun _ => iprop(True)) := by
  iintro Hf
  hl_rec
  hl_pures
  iapply pwp_seq
  iapply pwp_acquire (P := P)
  iintro HP
  hl_pures
  iapply pwp_seq
  iapply pwp_wand
  isplitl [Hf HP]
  · iapply Hf $$ HP
  iintro %v HP
  hl_pures
  iapply pwp_release (P := P)
  isplitl [HP]
  · iexact HP
  · itrivial

/-- **(i) With a table handle.** The lock was created by the static library over a table, and the
client holds the handle `isLockAt γ Res l P`: the bridge `pwp_of_lock_at` removes the
per-instance interface, after which `crit_spec` applies as it is (at `lockIface l P ∪ J`). -/
theorem crit_at {γ : Nat} {Res : Val → QProp I B GF} [J.PersFrame]
    [Iface.Sub (lockLibIface γ Res) J] :
    isLockAt γ Res l P ∗ (P -∗ pwp S d J ⊥ E hl(v(&f) #()) (fun _ => P)) ⊢
      pwp S d J X E hl(v(&critV) v((&l, &f))) (fun _ => iprop(True)) := by
  iintro ⟨#Hl, Hf⟩
  iapply pwp_of_lock_at (γ := γ) (Res := Res)
  isplitl []
  · iexact Hl
  iapply crit_spec (J := lockIface l P ∪ J) (P := P)
  iintro HP
  iapply pwp_sub_iface (J := J)
  iapply Hf $$ HP

variable [LabelGS I B GF U] {s b : I} {N : Name → Prop}

omit [TokenIn Val B] in
/-- **(ii) With a direct handle.** The lock is of a rank `s` below the level `b` of the client,
whose handle `isLock s N l P` is an invariant: `pwp_of_isLock` links the lock in place, at the
client's level, with the client's interface `J` as the residual interface, after which
`crit_spec` applies as it is. For any `P` with a rank, and any `J` that keeps the names of the
lock. -/
theorem crit_isLock [HasRank P s] [J.Composable] [J.PersFrame] [J.KeepsNames (nspace s N)]
    (h : s < b) (hE : NSet.Subset (nspace s N) E) :
    isLock s N l P ∗ (P -∗ pwpAt b J ⊥ E hl(v(&f) #()) (fun _ => P)) ⊢
      pwpAt b J ⊥ E hl(v(&critV) v((&l, &f))) (fun _ => iprop(True)) := by
  iintro ⟨#Hl, Hf⟩
  iapply pwp_of_isLock h hE
  isplitl []
  · iexact Hl
  iapply crit_spec (J := lockIface l P ∪ J) (P := P)
  iintro HP
  iapply pwp_sub_iface (J := J)
  iapply Hf $$ HP

omit [TokenIn Val B] in
/-- **(iii) Per instance, at a link.** The client is verified at the rank `s` of the lock against
the interface of the one lock (`crit_spec` at `lockIface l P`) and linked with it
(`CallSpec.pwpAt_link`, `Lock.implements`): a judgment at every level `b` above `s`, against
every composable interface and at every hypothesis (a closed program at `∅` and `⊥`). -/
theorem crit_linked [HasRank P s] (h : s < b) {J' : QIface I B GF} [J'.Composable]
    {X : Cfg I B GF → QProp I B GF} :
    isLock s N l P ∗ (P -∗ pwpAt s (lockIface l P) ⊥ (cut s) hl(v(&f) #()) (fun _ => P)) ⊢
      pwpAt b J' X (cut b) hl(v(&critV) v((&l, &f))) (fun _ => iprop(True)) := by
  iintro ⟨#Hl, Hf⟩
  iapply CallSpec.pwpAt_link h Lock.implements (union_cut_nspace_subset_cut h)
  isplitl []
  · iexact Hl
  iapply crit_spec (J := lockIface l P) (P := P)
  iexact Hf

end Crit

/-! ### The direct handle, created at run time -/

/-- Create a lock and run a critical section of it: on `f`, `crit (newLock #(), f)`. -/
def newCritV : Val := hl_val(λ f, let l := v(&newLockV) #(); v(&critV) (l, f))

section NewCrit

variable [LabelGS I B GF U] {s b : I} {N : Name → Prop} {J : QIface I B GF} {f : Val}
  {P : QProp I B GF}

omit [TokenIn Val B] in
/-- Code at the level `b` creates, at run time, a lock protecting any `P` of a rank `s` below `b`
(`newLock_spec`, then the invariant by `isLock_alloc`, at `b`) and uses it through its direct
handle (`crit_isLock`), against every interface `J` that keeps the names of the lock. -/
theorem newCrit_spec [HasRank P s] [J.Composable] [J.PersFrame] [J.KeepsNames (nspace s N)]
    (h : s < b) (hN : NSet.Infinite N) :
    P ∗ (P -∗ pwpAt b J ⊥ (cut b) hl(v(&f) #()) (fun _ => P)) ⊢
      pwpAt b J ⊥ (cut b) hl(v(&newCritV) v(&f)) (fun _ => iprop(True)) := by
  iintro ⟨HP, Hf⟩
  hl_rec
  hl_bind
  iapply newLock_spec
  iintro %c Hc
  hl_pures
  imod isLock_alloc (D := LabelGS.interp) (r := s) (N := N) (P := P) (c := c) hN
    (nspace_subset_cut h) $$ [Hc HP] with #Hl
  · isplitl [Hc]
    · iexact Hc
    · iexact HP
  iapply crit_isLock (N := N) h (nspace_subset_cut h)
  isplitl []
  · iexact Hl
  · iexact Hf

/-- A task of the queue library of rank `r` that creates a lock protecting any `P` of a rank `s`
below `r` and runs a critical section of it: `newCrit_spec` at the interface of the queue
library, which keeps the names of the lock (`keepsNames_queueLib`). The lock is created by the
task, at run time, with no interface for it. -/
example {r : I} {γ : Nat} [HasRank P s] (h : s < r) (hN : NSet.Infinite N) :
    P ∗ (P -∗ pwpAt r (queueLibIface r γ) ⊥ (cut r) hl(v(&f) #()) (fun _ => P)) ⊢
      taskWp r (queueLibIface r γ) newCritV f :=
  haveI := keepsNames_queueLib (B := B) (GF := GF) (γ := γ) (nspace_subset_cut (N := N) h)
  newCrit_spec h hN

end NewCrit

/-! ## Locks at the rank of the queue, created by a task -/

/-- On `(l, (c, q))`: take the task stored in the cell `c` under the lock `l`, store `noop` in its
place, and put the task taken into the queue `q`. -/
def swapV : Val := hl_val(λ p,
  v(&acquireV) (fst(p));
  let t := !(fst(snd(p)));
  fst(snd(p)) ← (v(&noopV), #());
  v(&releaseV) (fst(p));
  v(&putV) (snd(snd(p))) t)

/-- On the queue `q`: create a cell holding `noop` and a lock for it, put two tasks `swap` on them
into `q`, and put itself again. -/
def makerV : Val := hl_val(rec maker q :=
  let c := ref((v(&noopV), #()));
  let l := v(&newLockV) #();
  v(&putV) q (v(&swapV), (l, (c, q)));
  v(&putV) q (v(&swapV), (l, (c, q)));
  v(&putV) q (maker, q))

/-- Create a queue and put `maker` into it. -/
def mainSlotV : Val := hl_val(λ _, let q := v(&initV) #(); v(&putV) q (v(&makerV), q); #())

section Slot

variable [LabelGS I B GF U] {r : I} {γq γl : Nat}

variable (r γq) in
/-- The resource of a slot: the cell `c` holds a task, runnable at the level `r` against the
interface of the queue library (a judgment of the level of the code that uses the lock). -/
def slotRes (c : Loc) : QProp I B GF :=
  iprop(∃ f a : Val, c ↦ hl_val((&f, &a)) ∗ taskWp r (queueLibIface r γq) f a)

/-- The resource of a slot, unfolded. -/
theorem slotRes_eq {c : Loc} :
    slotRes (B := B) (GF := GF) r γq c =
      iprop(∃ f a : Val, c ↦ hl_val((&f, &a)) ∗ taskWp r (queueLibIface r γq) f a) :=
  rfl

/-- The resource of a slot gives a task in the cell. -/
theorem slotRes_elim {c : Loc} :
    slotRes (B := B) (GF := GF) r γq c ⊢
      iprop(∃ f a : Val, c ↦ hl_val((&f, &a)) ∗ taskWp r (queueLibIface r γq) f a) :=
  .rfl

/-- A task in the cell gives the resource of a slot. -/
theorem slotRes_intro {c : Loc} {f a : Val} :
    c ↦ hl_val((&f, &a)) ∗ taskWp r (queueLibIface r γq) f a ⊢
      slotRes (B := B) (GF := GF) r γq c := by
  rw [slotRes_eq]
  iintro ⟨Hc, Hwp⟩
  iexists f, a
  isplitl [Hc]
  · iexact Hc
  · iexact Hwp

/-- The resource of a slot has the rank `r` of the queue: the rank of its unfolding, found by
instance search (the task by `hasRank_taskWp`). -/
instance hasRank_slotRes {c : Loc} : HasRank (slotRes (B := B) (GF := GF) r γq c) r :=
  inferInstanceAs
    (HasRank iprop(∃ f a : Val, c ↦ hl_val((&f, &a)) ∗ taskWp r (queueLibIface r γq) f a) r)

variable {Res : Val → QProp I B GF} {J : QIface I B GF}

/-- The task `swap` on `(l, (c, q))`, from the handle of the lock `l` protecting the slot `c` and
the token of the queue `q`, against every interface that contains the interfaces of
the two libraries, over any table: the rules of the handle (`pwp_acquire_at`, `pwp_release_at`)
move the slot's resource, and the task taken out, specified against the queue library, is raised
to `J` (`pwp_sub_iface`) before `put`. -/
theorem swap_spec [Iface.Sub (queueLibIface r γq) J]
    [Iface.Sub (lockLibIface γl Res) J] {l q : Val} {c : Loc} :
    isLockAt γl Res l (slotRes r γq c) ∗ tok γq q ⊢ taskWp r J swapV hl_val((&l, (#c, &q))) := by
  iintro ⟨#Hl, #Hq⟩
  hl_rec
  hl_pures
  iapply pwp_seq
  iapply pwp_acquire_at (γ := γl) (Res := Res) (l := l) (P := slotRes r γq c)
  isplitl []
  · iexact Hl
  iintro HS
  icases slotRes_elim $$ HS with ⟨%f, %a, Hc, Hwp⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_seq
  iapply gwp_store $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_seq
  iapply pwp_release_at (γ := γl) (Res := Res) (l := l) (P := slotRes r γq c)
  isplitl []
  · iexact Hl
  isplitl [Hc]
  · iapply slotRes_intro
    isplitl [Hc]
    · iexact Hc
    · iapply noop_taskWp
  hl_pures
  iapply pwp_put_tok r (γ := γq) (q := q) (f := f) (a := a)
  isplitl []
  · iexact Hq
  isplitl [Hwp]
  · iright
    iapply pwp_sub_iface (J := queueLibIface r γq)
    iexact Hwp
  · itrivial

variable (r γq) in
/-- The coinduction hypothesis of `maker` on the queue `q`: its call, with the token of `q`. -/
abbrev makerHyp (q : Val) : Cfg I B GF → QProp I B GF := fun a =>
  iprop(⌜a = (cut r, hl(v(&makerV) v(&q)), fun _ => iprop(True))⌝ ∗ tok γq q)

/-- One round of `maker`: allocate the cell, create the lock protecting the slot
(`pwp_newLock_at`: the slot's resource is an entry of the table, found by instance search), put the
two tasks `swap` (`swap_spec`, from the lock's handle and the queue's token), and put `maker`
again, as the coinduction hypothesis. -/
theorem makerHyp_pwp [Iface.Sub (queueLibIface r γq) J]
    [Iface.Sub (lockLibIface γl Res) J] [∀ c, InTable Res (slotRes r γq c)] (q : Val)
    (a : Cfg I B GF) :
    makerHyp r γq q a ⊢ pwpAt r J (makerHyp r γq q) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hq⟩
  subst ha
  hl_rec
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply pwp_newLock_at (γ := γl) (Res := Res) (slotRes r γq c)
  isplitl [Hc]
  · iapply slotRes_intro
    isplitl [Hc]
    · iexact Hc
    · iapply noop_taskWp
  iintro %l #Hl
  hl_pures
  iapply pwp_seq
  iapply pwp_put_tok r (γ := γq) (q := q) (f := swapV) (a := hl_val((&l, (#c, &q))))
  isplitl []
  · iexact Hq
  isplitl []
  · iright
    iapply pwp_of_bot
    iapply swap_spec (γq := γq) (γl := γl) (Res := Res)
    isplitl []
    · iexact Hl
    · iexact Hq
  hl_pures
  iapply pwp_seq
  iapply pwp_put_tok r (γ := γq) (q := q) (f := swapV) (a := hl_val((&l, (#c, &q))))
  isplitl []
  · iexact Hq
  isplitl []
  · iright
    iapply pwp_of_bot
    iapply swap_spec (γq := γq) (γl := γl) (Res := Res)
    isplitl []
    · iexact Hl
    · iexact Hq
  hl_pures
  iapply pwp_put_tok r (γ := γq) (q := q) (f := makerV) (a := q)
  isplitl []
  · iexact Hq
  isplitl []
  · ileft
    isplitr
    · ipureintro; rfl
    · iexact Hq
  · itrivial

/-- The task `maker`, from the token of its queue, against every interface that
contains the interfaces of the two libraries, over every table that has the slots among its
entries: by the coinduction of `pwp`. Each time it runs it creates a lock, at run time, whose
resource holds a judgment at the level `r` of the code that uses the lock. -/
theorem maker_spec [Iface.Sub (queueLibIface r γq) J]
    [Iface.Sub (lockLibIface γl Res) J] [∀ c, InTable Res (slotRes r γq c)] {q : Val} :
    tok γq q ⊢ taskWp r J makerV q := by
  iintro #Hq
  iapply pwp_pcoind (makerHyp_pwp (r := r) (γq := γq) (γl := γl) (Res := Res) (J := J) q)
  isplitr
  · ipureintro; rfl
  · iexact Hq

/-- **The client, one proof.** `mainSlot` at the level `r` against the union of the interfaces of
the queue library and of the lock library over any table that has the slots among its entries:
create a queue and put `maker` into it. -/
theorem mainSlot_spec [∀ c, InTable Res (slotRes r γq c)] :
    ⊢ pwpAt r (qlLibIface r γq γl Res) ⊥ (cut r) hl(v(&mainSlotV) #()) (fun _ => iprop(True)) := by
  hl_rec
  hl_bind
  iapply pwp_init r (γ := γq)
  iintro %q #Hq
  hl_pures
  iapply pwp_seq
  iapply pwp_put_tok r (γ := γq) (q := q) (f := makerV) (a := q)
  isplitl []
  · iexact Hq
  isplitl []
  · iright
    iapply maker_spec (γq := γq) (γl := γl) (Res := Res)
    iexact Hq
  hl_pures
  hl_value
  itrivial

end Slot

/-- The table of the slots of the queue library of rank `r` over the registry `γq`: the entry at
`#c` is the resource of the slot `c`. -/
abbrev slotTab [LabelGS I B GF U] (r : I) (γq : Nat) : Val → QProp I B GF :=
  Table.ofLoc (slotRes r γq)

/-- `mainSlot` is safe: from the empty heap, however the main thread, the workers of the queue and
the tasks they run interleave, no thread of any reachable configuration is stuck
(`pwpAt_adequacy_tokFree_noLabels` at the base `QBase`, in the world `Over NoLabels RegF` at the
ranks `Nat`, with no names, at the level `3`: the queues and the locks at rank `1`, their master
invariants at rank `2`; the registries `0` (queues) and `1` (locks) taken from the free registries
of the initial base; both master invariants allocated and both libraries linked at once by
`qlLib_closed`, with the lock library over the table of the slots at the rank of the queue). -/
theorem mainSlot_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainSlotV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  refine (pwpAt_adequacy_tokFree_noLabels (I := Nat) (G := RegCam Val) (b := 3)
    (GF := Over NoLabels RegF) (φ := fun _ => True) ?_ es' σ' hsteps).1
  intro _
  iintro Hfree
  ihave ⟨Hfree, Hq⟩ := TokenG.tokFree_take (γ := 0) List.not_mem_nil $$ Hfree
  ihave ⟨-, Hl⟩ := TokenG.tokFree_take (γ := 1) (γs := [0]) (by decide) $$ Hfree
  iapply qlLib_closed (r := 1) (rl := 1) (Res := slotTab 1 0) (Nq := fun _ => True)
    (Mq := fun _ => True) (Nl := fun _ => True) (Ml := fun _ => True) (Rank.le_rfl)
    (Nat.lt_succ_self 2) NSet.infinite_univ NSet.infinite_univ NSet.infinite_univ NSet.infinite_univ
  isplitl [Hq]
  · iexact Hq
  isplitl [Hl]
  · iexact Hl
  · iapply mainSlot_spec

/-! ## Tables compose -/

/-- The table of the counters and of the slots: the counter resource of `c` at `injl #c`, the
resource of the slot `c` at `injr #c`. -/
abbrev bothTab [LabelGS I B GF U] (r : I) (γq : Nat) : Val → QProp I B GF :=
  Table.sum (Table.ofLoc counterRes) (slotTab r γq)

/-- Both kinds of resource are entries of the sum, found by instance search; the sum has the rank
`r` (the maximum of the rank zero of the counters and the rank `r` of the slots), and the lock
library over it preserves fitting at `r`. -/
example [LabelGS I B GF U] {r : I} {γq γl : Nat} {c : Loc} :
    InTable (bothTab (B := B) (GF := GF) r γq) (counterRes c) ∧
      InTable (bothTab (B := B) (GF := GF) r γq) (slotRes r γq c) ∧
      (∀ x, HasRank (bothTab (B := B) (GF := GF) r γq x) r) ∧
      (lockLib γl (bothTab (B := B) (GF := GF) r γq)).FitsAt r :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `mainSlot` with the lock library over the sum: the same proof (`mainSlot_spec`, generic in the
table), at the sum. -/
example [LabelGS I B GF U] {r : I} {γq γl : Nat} :
    ⊢ pwpAt r (qlLibIface r γq γl (bothTab (B := B) (GF := GF) r γq)) ⊥ (cut r)
        hl(v(&mainSlotV) #())
      (fun _ => iprop(True)) :=
  mainSlot_spec

/-- A program with both kinds of lock: create a queue and put `maker` into it (locks over slots,
created by the tasks), then allocate a counter `c` and a lock `l` for it, put the task
`incr (l, c)` into the queue, and read the counter under the lock. -/
def mainBothV : Val := hl_val(λ _,
  let q := v(&initV) #();
  v(&putV) q (v(&makerV), q);
  let c := ref(#0);
  let l := v(&newLockV) #();
  v(&putV) q (v(&incrV), (l, c));
  v(&acquireV) l;
  let n := !c;
  v(&releaseV) l;
  n)

section Both

variable [LabelGS I B GF U] {r : I} {γq γl : Nat} {Res : Val → QProp I B GF}

/-- **The client of both kinds of lock, one proof**, against the union of the interfaces of the
two libraries over every table that has the counters and the slots among its entries: the lock of
the counter is created with the rule of the handle at `counterRes c` (`pwp_newLock_at`), the task
`incr` is the per-instance lemma `incr_taskWp` of `Examples/ProgramLogic/Compose/TaskQueueLock.lean`, moved by
the bridge of the handle (`pwp_of_lock_at`), and the counter is read with the rules of the handle.
-/
theorem mainBoth_spec [∀ c, InTable Res (counterRes c)] [∀ c, InTable Res (slotRes r γq c)] :
    ⊢ pwpAt r (qlLibIface r γq γl Res) ⊥ (cut r) hl(v(&mainBothV) #())
      (fun v => iprop(⌜TaskQueueLock.result3 v⌝)) := by
  hl_rec
  hl_bind
  iapply pwp_init r (γ := γq)
  iintro %q #Hq
  hl_pures
  iapply pwp_seq
  iapply pwp_put_tok r (γ := γq) (q := q) (f := makerV) (a := q)
  isplitl []
  · iexact Hq
  isplitl []
  · iright
    iapply maker_spec (γq := γq) (γl := γl) (Res := Res)
    iexact Hq
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply pwp_newLock_at (γ := γl) (Res := Res) (counterRes c)
  isplitl [Hc]
  · iexists 0
    iexact Hc
  iintro %l #Hl
  hl_pures
  iapply pwp_seq
  iapply pwp_put_tok r (γ := γq) (q := q) (f := incrV) (a := hl_val((&l, #c)))
  isplitl []
  · iexact Hq
  isplitl []
  · iright
    iapply pwp_of_lock_at (γ := γl) (Res := Res) (l := l) (P := counterRes c)
    isplitl []
    · iexact Hl
    -- Instance search does not find this one: the instance term exceeds `synthInstance.maxSize`.
    haveI : (lockIface l (counterRes c) ∪ qlLibIface r γq γl Res).Composable :=
      Iface.composable_union
    iapply TaskQueueLock.incr_taskWp
  hl_pures
  iapply pwp_seq
  iapply pwp_acquire_at (γ := γl) (Res := Res) (l := l) (P := counterRes c)
  isplitl []
  · iexact Hl
  iintro ⟨%n, Hc⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_seq
  iapply pwp_release_at (γ := γl) (Res := Res) (l := l) (P := counterRes c)
  isplitl []
  · iexact Hl
  isplitl [Hc]
  · iexists n
    iexact Hc
  hl_pures
  hl_value
  ipureintro
  exact ⟨n, rfl⟩

end Both

/-- `mainBoth` is safe, and if the main thread returns, it returns an integer (as
`mainSlot_safe`, with the lock library over the sum of the two tables, at the rank `1` of the
queue). -/
theorem mainBoth_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainBothV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → TaskQueueLock.result3 v) := by
  refine pwpAt_adequacy_tokFree_noLabels (I := Nat) (G := RegCam Val) (b := 3)
    (GF := Over NoLabels RegF) (φ := TaskQueueLock.result3) ?_ es' σ' hsteps
  intro _
  iintro Hfree
  ihave ⟨Hfree, Hq⟩ := TokenG.tokFree_take (γ := 0) List.not_mem_nil $$ Hfree
  ihave ⟨-, Hl⟩ := TokenG.tokFree_take (γ := 1) (γs := [0]) (by decide) $$ Hfree
  iapply qlLib_closed (r := 1) (rl := 1) (Res := bothTab 1 0) (Nq := fun _ => True)
    (Mq := fun _ => True) (Nl := fun _ => True) (Ml := fun _ => True) (Rank.le_rfl)
    (Nat.lt_succ_self 2) NSet.infinite_univ NSet.infinite_univ NSet.infinite_univ NSet.infinite_univ
  isplitl [Hq]
  · iexact Hq
  isplitl [Hl]
  · iexact Hl
  · iapply mainBoth_spec

end LockHandle
end NoStepIndex

end

end
