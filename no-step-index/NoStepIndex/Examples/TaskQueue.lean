import NoStepIndex.Program.HeapLang
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Invariants
import NoStepIndex.Tower.Adequacy

/-! # A task queue whose tasks put tasks into it, with no later

Lantana's key example of impredicativity (`Lantana/HeapLang/Examples/TaskQueue.lean` and
`TaskQueueClient.lean`, in the step-indexed logic): a queue whose invariant stores, for every
queued task `(f, a)`, a resource `P` and the task's specification; a worker thread takes the
tasks out and runs them; a *reentrant* task, when run, puts a successor into the same queue, so
its specification mentions the queue whose invariant stores it. In Iris this is the guarded
fixed point through the later. Here the handle of the queue's invariant (rank `Rank.succ r`) is
not storable in its body (rank `r`, `not_fits_isQueue`), and a `cwp` that may open the invariant
does not fit at `r` either.

**The design.** The body stores, per task, a resource of rank at most `r` and a *pure* fact:
membership in a class of tasks. A task is not given the handle of the queue but the
*permission to put* tasks of the class, and the class occurs in that permission only to the left
of a wand, so the operator is *monotone* and the class is its greatest fixed point
(Knaster–Tarski, defined directly as the union of the post-fixed points):

    PutSpec q J        := □ ∀ f a P, ⌜J f a P⌝ -∗ P -∗ cwp S (dec D) S (put q (f, a)) (λ _, True)
    RunHyp q X         := □ X (S, runTask q, λ _, True)
    Contract q J f a P := Fits r P ∧ ∀ X,
                          ⊢ PutSpec q J -∗ RunHyp q X -∗ P -∗ cpwp S (dec D) X S (f a) (λ _, True)
    TaskClass q        := the greatest fixed point of `Contract q`

`RunHyp q X` is the coinduction hypothesis of `runTask` (parameterized coinduction, `cpwp` and
`cwp_pcoind`), "running a task of this queue is safe", available after a step: a task may itself
call `runTask`. The full mask is the domain `S`.

**Programs** (HeapLang; the queue is `q = (lock, cell)`, the cell holds a functional list, LIFO):

    acquire := rec loop l := if xchg(l, #true) then loop l else #()            -- spin lock
    release := λ l, l ← #false
    put     := λ q t, acquire (fst q); snd q ← injr (t, !(snd q)); release (fst q)
    take    := λ q, acquire (fst q);
                 match !(snd q) with
                 | injl _ => release (fst q); injl #()
                 | injr p => snd q ← snd p; release (fst q); injr (fst p)
    runTask := λ q, match take q with injl _ => #() | injr t => (fst t) (snd t)
    worker  := rec loop q := runTask q; loop q
    init    := λ _, let q := (ref #false, ref (injl #())); fork (worker q); q

(`acquireV`, `releaseV`, `putV`, `takeV`, `runTaskV`, `workerV`, `initV`.)

**The lock invariant**, native, at the rank `r` of the queue (generic: any rank type `I`, any
`r`), in the namespace `N`, over any domain `S` containing its names and at any interpretation
`D` of the application labels:

    taskRes q t        := ∃ f a P, ⌜t = (f, a)⌝ ∗ ⌜TaskClass q f a P⌝ ∗ P
    queueBody l c q    := l ↦ #true ∨
                          (l ↦ #false ∗ ∃ ts, c ↦ listVal ts ∗ [∗list] t ∈ ts, taskRes q t)
    isQueue N q        := ∃ l c, ⌜q = (#l, #c)⌝ ∗ invP N (queueBody l c q)

The body fits at `r` because the pure guard gives `Fits r P` (`fits_taskRes`); the rank is given
by a manual instance (`hasRank_queueBody`). The body depends on the value `q`, known after the
two cells are allocated and before the invariant is.

| Lantana (step-indexed) | here |
|---|---|
| `isTask ℓ f a K`: `P` and a triple `taskAt` | `taskRes q t`: `P` and `⌜TaskClass q f a P⌝` |
| `isTaskQueue ql γ ℓ` | `isQueue S D r N q` (persistent, rank `Rank.succ r`) |
| `putTask_spec` (handle and `isTask`) | `put_spec : isQueue q ⊢ PutSpec q (TaskClass q)` |
| `runTask_spec` | `runTask_spec` (`cwp_pcoind`, hypothesis `runHyp`); `task_run` |
| `worker_spec`, `init_spec` (Löb induction) | `worker_spec`, `init_spec` (`cwp_pcoind`) |
| Löb induction of `decrReentrant_spec` | `decr_taskClass` (on `n`), `decr_taskClass_coind` |
| its task holds `isTaskQueue` (under a later) | its task holds the put permission, no handle |

(Lantana's `taskAt` is stored in the queue's invariant under a later; the last two rows are in
`TaskQueueClient.lean`.)

## What is shown

* The class: `contract_mono`, `taskClass_unfold` (`TaskClass q f a P ↔ Contract q (TaskClass q)
  f a P`, exactly, with no later), `taskClass_coind` (strong: the family may fall back on the
  class), `TaskClass.fits`.
* Deposit: `taskClass_of_cwp` (a task whose `cwp` needs only its resource) and
  `taskClass_of_putSpec` (a task whose `cwp` may put any task of the class, itself included).
  Resumption: `TaskClass.contract`, and in plain form `task_run`: a task of the class runs from
  its resource and the handle (the contract at the hypothesis `cwp` itself, `cpwp_cwp`).
* `put_spec`: the put permission from the handle (acquire, push the task with its resource and
  its pure membership, release). `take_spec`, `acquire_spec`, `release_spec`.
* `runTask_spec : isQueue q ⊢ cwp S (dec D) S (runTask q) (λ _, True)`, by `cwp_pcoind` with the
  hypothesis `runHyp` (the call of `runTask` with the handle): the dequeued task is run by its
  contract at that very hypothesis, which is persistent, so `RunHyp` is given by the handle.
* `worker_spec` (postcondition `False`: it never returns) and `init_spec` (the fork included).
* The boundary: `not_fits_isQueue` (the handle of a queue `(#l, #c)` in a nonempty namespace does
  not fit at `r`), and generally `not_fits_of_entails_isQueue` and
  `not_taskClass_of_entails_isQueue`: no satisfiable resource that gives the handle is the stored
  resource of a task (`not_fits_of_entails_exists_tag`, added in `Tower/Cut.lean`).

## What is not shown

* Safety only: `cwp` is partial, the postconditions are `True`, a task returns nothing to the
  worker; nothing about fairness or liveness (Lantana's obligations and fuel).
* The contracts are closed validities: anything persistent that a task needs must be in its
  resource `P`, so of rank at most `r`, or be the put permission or the run hypothesis. A task
  cannot hold the handle of its own queue (the boundary), nor of another queue of rank `r` or
  more; two queues whose tasks put into each other are not covered.
* A task may call `runTask` only in *tail position*: `RunHyp` gives `X` at the configuration
  `(S, runTask q, λ _, True)`, and `cpwp` reaches its hypothesis only at the whole thread (its
  bind rule `cpwp_bind` has a `cwp` inside, not a `cpwp`). A task `λ q, runTask q; e` would need a
  parameterized coinduction up to evaluation contexts, which the logic does not have; it is not
  shown in or out of the class.
* Without `RunHyp` (a contract with a plain `cwp`) the helper of `TaskQueueClient.lean` would need
  `runTask_spec`, that is the handle, inside a closed validity; we expect it to be outside that
  class (the put permission does not make `take` safe) but do not prove it.

## What was awkward

* *The rank of the body.* Instance search does not find the rank of `∃ P, ⌜TaskClass … P⌝ ∗ P`
  (the rank comes from the guard): `fits_pure_sep` by hand and a manual `HasRank` instance. The
  body is a `def` (so that the instance is the one found), with the allocation and the accessor
  stated with the unfolded body (`queueInv_alloc`, `queueInv_acc`), so that the proof mode never
  has to unfold it.
* *Coinduction hypotheses at calls.* The hypotheses of `acquire`, `runTask`, the worker (and
  `wait` in the client) are their calls; the loop reaches the call again after the step of an
  `if` or of the sequencing closure, by `cpwp_pure_reshape_coind` (added in
  `Program/HeapLang.lean`). For the worker the sequencing closure first takes its step to a value
  (`hl_pure_step`), then the β-step is the one into the hypothesis.
* `listVal` (by pattern matching) needs `listVal_nil`, `listVal_cons` before `iexact`; a call of
  the two-argument `put` is focused by `cwp_seq`, and `put` is applied after the pure step that
  builds the pair `(f, a)`.
* `cpwp_cwp` (`cpwp` at the hypothesis `cwp` is `cwp`, by strong coinduction) was added in
  `Program/WeakestPre.lean`.

Nothing else needed an annotation: opening the lock invariant gives the stored resources
themselves, the class membership is used as a Lean fact (`hTC.contract.2 X`), and the
parameterized contract cost nothing beyond the quantifier over `X`. -/

noncomputable section

namespace NoStepIndex
namespace TaskQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation

/-! ## Programs -/

/-- The spin lock's acquire: exchange `#true` in until `#false` comes out. -/
def acquireV : Val := hl_val(rec loop l := if xchg(l, #true) then loop l else #())

/-- The spin lock's release. -/
def releaseV : Val := hl_val(λ l, l ← #false)

/-- Put the task `t` into the queue `q = (lock, cell)`: push it on the list in the cell. -/
def putV : Val :=
  hl_val(λ q t, v(&acquireV) (fst(q)); snd(q) ← injr((t, !snd(q))); v(&releaseV) (fst(q)))

/-- Take a task out of the queue: `injl #()` if it is empty, `injr t` for its first task `t`. -/
def takeV : Val :=
  hl_val(λ q, v(&acquireV) (fst(q));
    match !snd(q) with
    | injl(_) => v(&releaseV) (fst(q)); injl(#())
    | injr(p) => snd(q) ← snd(p); v(&releaseV) (fst(q)); injr(fst(p)))

/-- Run one task of the queue, if there is one: a task `t = (f, a)` is run as `f a`. -/
def runTaskV : Val :=
  hl_val(λ q, match v(&takeV) q with
    | injl(_) => #()
    | injr(t) => (fst(t)) (snd(t)))

/-- The worker: run the tasks of the queue, for ever. -/
def workerV : Val := hl_val(rec loop q := v(&runTaskV) q; loop q)

/-- Create a queue (an unlocked lock and an empty list) and fork a worker on it. -/
def initV : Val :=
  hl_val(λ _, let q := (ref(#false), ref(injl(#()))); fork(v(&workerV) q); q)

/-- The value of a list of tasks: `injl #()` for the empty list, `injr (t, ts)` for `t :: ts`. -/
def listVal : List Val → Val
  | [] => hl_val(injl(#()))
  | t :: ts => hl_val(injr((&t, &(listVal ts))))

/-- The value of the empty list. -/
theorem listVal_nil : listVal [] = hl_val(injl(#())) := rfl

/-- The value of a nonempty list. -/
theorem listVal_cons (t : Val) (ts : List Val) :
    listVal (t :: ts) = hl_val(injr((&t, &(listVal ts)))) := rfl

/-! ## The setting -/

/-- The base algebra: the heap, and no further ghost state. -/
abbrev QBase : Type := HeapCam Loc (Option Val) × Unit

/-- The propositions: the tower at the rank type `I` over the heap, with the application labels
`U` (any: the invariants of this file are native). -/
abbrev QProp (I : Type) [Rank I] (U : Type → Type) : Type := IProp I QBase U

variable {I : Type} [Rank I] {U : Type → Type}

/-- A configuration of the weakest precondition: a mask, an expression, a postcondition. -/
abbrev Cfg (I : Type) [Rank I] (U : Type → Type) : Type :=
  NSet (IName I) × Exp × (Val → QProp I U)

section Defs

variable (S : NSet (IName I)) (D : (r : I) → U (Carrier QBase U r) → QProp I U) (r : I)

/-- The permission to put tasks of the class `J` into the queue `q`: for every task `(f, a)` and
resource `P` in `J`, `put q (f, a)` is safe from `P`. -/
abbrev PutSpec (q : Val) (J : Val → Val → QProp I U → Prop) : QProp I U :=
  iprop(□ ∀ (f a : Val) (P : QProp I U), ⌜J f a P⌝ -∗ P -∗
    cwp S (dec D) S hl(v(&putV) v(&q) v((&f, &a))) (fun _ => iprop(True)))

/-- The coinduction hypothesis `X` at "running a task of the queue `q`", persistently. -/
abbrev RunHyp (q : Val) (X : Cfg I U → QProp I U) : QProp I U :=
  iprop(□ X (S, hl(v(&runTaskV) v(&q)), fun _ => iprop(True)))

/-- The contract of a task `(f, a)` with the resource `P`, for a candidate class `J`: `P` fits at
the rank `r` of the queue, and `f a` is safe from `P`, the permission to put tasks of `J`, and the
hypothesis that running a task of the queue is safe (usable after a step), for every coinduction
hypothesis `X`. -/
def Contract (q : Val) (J : Val → Val → QProp I U → Prop) (f a : Val) (P : QProp I U) : Prop :=
  Fits r P ∧ ∀ X : Cfg I U → QProp I U,
    ⊢ PutSpec S D q J -∗ RunHyp S q X -∗ P -∗
      cpwp S (dec D) X S hl(v(&f) v(&a)) (fun _ => iprop(True))

/-- The class of the tasks of the queue `q`: the greatest fixed point of `Contract S D r q`, the
union of its post-fixed points. -/
def TaskClass (q : Val) (f a : Val) (P : QProp I U) : Prop :=
  ∃ J : Val → Val → QProp I U → Prop,
    (∀ f a P, J f a P → Contract S D r q J f a P) ∧ J f a P

end Defs

/-! ## The class of tasks: a greatest fixed point -/

section Class

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {q : Val}

/-- The put permission is antitone in the class. -/
theorem putSpec_anti {J J' : Val → Val → QProp I U → Prop} (h : ∀ f a P, J f a P → J' f a P) :
    PutSpec S D q J' ⊢ PutSpec S D q J := by
  iintro #H
  imodintro
  iintro %f %a %P %hJ HP
  iapply H $$ %f %a %P
  · ipureintro; exact h f a P hJ
  · iexact HP

/-- The contract is monotone in the class: the class occurs only in the put permission, to the
left of a wand. -/
theorem contract_mono {J J' : Val → Val → QProp I U → Prop} (h : ∀ f a P, J f a P → J' f a P)
    {f a : Val} {P : QProp I U} (hc : Contract S D r q J f a P) : Contract S D r q J' f a P := by
  refine ⟨hc.1, fun X => ?_⟩
  iintro HJ' HX HP
  iapply hc.2 X $$ [HJ'] HX HP
  iapply putSpec_anti h
  iexact HJ'

/-- Every post-fixed point of the contract is below the class. -/
theorem le_taskClass {J : Val → Val → QProp I U → Prop}
    (hJ : ∀ f a P, J f a P → Contract S D r q J f a P) {f a : Val} {P : QProp I U}
    (h : J f a P) : TaskClass S D r q f a P :=
  ⟨J, hJ, h⟩

/-- Resumption: a task of the class satisfies the contract at the class. -/
theorem TaskClass.contract {f a : Val} {P : QProp I U} (h : TaskClass S D r q f a P) :
    Contract S D r q (TaskClass S D r q) f a P :=
  let ⟨_, hJ, hfa⟩ := h
  contract_mono (fun _ _ _ h' => le_taskClass hJ h') (hJ f a P hfa)

/-- Deposit: a task that satisfies the contract at the class is in the class. -/
theorem taskClass_of_contract {f a : Val} {P : QProp I U}
    (h : Contract S D r q (TaskClass S D r q) f a P) : TaskClass S D r q f a P :=
  le_taskClass (J := Contract S D r q (TaskClass S D r q))
    (fun _ _ _ h' => contract_mono (fun _ _ _ h'' => TaskClass.contract h'') h') h

/-- The class is a fixed point of the contract: membership is exactly the contract at the class
itself, with no later. -/
theorem taskClass_unfold {f a : Val} {P : QProp I U} :
    TaskClass S D r q f a P ↔ Contract S D r q (TaskClass S D r q) f a P :=
  ⟨TaskClass.contract, taskClass_of_contract⟩

/-- Coinduction, in the strong form: a family whose members satisfy the contract at the family
joined with the class is below the class. -/
theorem taskClass_coind {J : Val → Val → QProp I U → Prop}
    (hJ : ∀ f a P, J f a P →
      Contract S D r q (fun f a P => J f a P ∨ TaskClass S D r q f a P) f a P)
    {f a : Val} {P : QProp I U} (h : J f a P) : TaskClass S D r q f a P :=
  le_taskClass (J := fun f a P => J f a P ∨ TaskClass S D r q f a P)
    (fun f a P h' => h'.elim (hJ f a P) fun h'' =>
      contract_mono (fun _ _ _ => .inr) h''.contract) (.inl h)

/-- A task of the class has a resource that fits at the rank of the queue. -/
theorem TaskClass.fits {f a : Val} {P : QProp I U} (h : TaskClass S D r q f a P) : Fits r P :=
  h.contract.1

/-- Deposit of a task whose weakest precondition needs only its resource. -/
theorem taskClass_of_cwp {f a : Val} {P : QProp I U} (hP : Fits r P)
    (h : ⊢ P -∗ cwp S (dec D) S hl(v(&f) v(&a)) (fun _ => iprop(True))) :
    TaskClass S D r q f a P := by
  refine taskClass_of_contract ⟨hP, fun X => ?_⟩
  iintro - - HP
  iapply cwp_cpwp
  iapply h $$ HP

/-- Deposit of a task whose weakest precondition may put tasks of the class, itself included. -/
theorem taskClass_of_putSpec {f a : Val} {P : QProp I U} (hP : Fits r P)
    (h : ⊢ PutSpec S D q (TaskClass S D r q) -∗ P -∗
      cwp S (dec D) S hl(v(&f) v(&a)) (fun _ => iprop(True))) :
    TaskClass S D r q f a P := by
  refine taskClass_of_contract ⟨hP, fun X => ?_⟩
  iintro #Hput - HP
  iapply cwp_cpwp
  iapply h $$ Hput HP

end Class

/-! ## The lock invariant -/

section Inv

variable (S : NSet (IName I)) (D : (r : I) → U (Carrier QBase U r) → QProp I U) (r : I)

/-- The resource of a queued task `t`: `t = (f, a)` with a resource `P` such that the task is in
the class (a pure fact), and `P` itself. -/
abbrev taskRes (q t : Val) : QProp I U :=
  iprop(∃ (f a : Val) (P : QProp I U), ⌜t = hl_val((&f, &a))⌝ ∗ ⌜TaskClass S D r q f a P⌝ ∗ P)

/-- The content of the queue while the lock is free: the cell `c` holds a list of tasks, each with
its resource. -/
abbrev queueContent (c : Loc) (q : Val) : QProp I U :=
  iprop(∃ ts : List Val, c ↦ listVal ts ∗ [∗list] t ∈ ts, taskRes S D r q t)

/-- The body of the lock invariant of the queue `q` with the lock `l` and the cell `c`: the lock
is taken, or it is free and the queue's content is in the invariant. -/
def queueBody (l c : Loc) (q : Val) : QProp I U :=
  iprop(l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent S D r c q))

/-- The resource of a queued task fits at the rank of the queue: the pure guard gives `Fits r P`
(`fits_pure_sep`). -/
theorem fits_taskRes (q t : Val) : Fits r (taskRes S D r q t) :=
  Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ =>
    fits_pure_sep fun _ => fits_pure_sep fun h => h.fits

/-- The body of the lock invariant fits at the rank of the queue. -/
theorem fits_queueBody (l c : Loc) (q : Val) : Fits r (queueBody S D r l c q) :=
  (fits_pointsTo r l _).or ((fits_pointsTo r l _).sep (Fits.exists fun _ =>
    (fits_pointsTo r c _).sep (Fits.bigSepL fun _ t => fits_taskRes S D r q t)))

/-- The rank of the body of the lock invariant is the rank `r` of the queue, given by hand
(instance search does not find the rank of the stored resources, which comes from a pure
guard). -/
instance hasRank_queueBody (l c : Loc) (q : Val) : HasRank (queueBody S D r l c q) r :=
  ⟨fits_queueBody S D r l c q⟩

/-- The queue `q`: a lock `l` and a cell `c`, with the lock invariant at the rank `r`, in the
namespace `N`. Persistent, of rank `Rank.succ r`. -/
abbrev isQueue (N : Name → Prop) (q : Val) : QProp I U :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ invP N (queueBody S D r l c q))

/-- The handle of a queue has the rank `Rank.succ r`. -/
example (N : Name → Prop) (q : Val) : HasRank (isQueue S D r N q) (Rank.succ r) := inferInstance

end Inv

section Acc

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {N : Name → Prop} {l c : Loc} {q : Val}

/-- Allocation of the lock invariant. -/
theorem queueInv_alloc (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) {E : NSet (IName I)} :
    iprop(l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent S D r c q)) ⊢
      fupd S (dec D) E E (invP N (queueBody S D r l c q)) :=
  invP_alloc (D := D) (P := queueBody S D r l c q) hN hNS

/-- The accessor of the lock invariant at the full mask `S`: opening yields the body, with no
later. -/
theorem queueInv_acc (hNS : NSet.Subset (nspace r N) S) :
    invP N (queueBody S D r l c q) ⊢ fupd S (dec D) S (NSet.diff S (nspace r N))
      iprop((l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent S D r c q)) ∗
        ((l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent S D r c q)) -∗
          fupd S (dec D) (NSet.diff S (nspace r N)) S emp)) :=
  invP_acc (D := D) (P := queueBody S D r l c q) hNS hNS

end Acc


/-! ## The lock, `put` and `take` -/

section Ops

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {N : Name → Prop} {l c : Loc} {q : Val}

variable (S D r N l c q) in
/-- The coinduction hypothesis of `acquire`: its call, with the handle of the lock invariant. -/
abbrev acquireHyp : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (S, hl(v(&acquireV) #l),
    fun v => iprop(⌜v = hl_val(#())⌝ ∗ queueContent S D r c q))⌝ ∗
    invP N (queueBody S D r l c q))

/-- One round of `acquire`: exchange `#true` into the lock; with `#true` out, call `acquire`
again (the hypothesis, after the step of the `if`); with `#false` out, the content is taken. -/
theorem acquireHyp_cpwp (hNS : NSet.Subset (nspace r N) S) (a : Cfg I U) :
    acquireHyp S D r N l c q a ⊢ cpwp S (dec D) (acquireHyp S D r N l c q) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hinv⟩
  subst ha
  hl_rec
  hl_bind
  imod queueInv_acc hNS $$ Hinv with ⟨(Hl | ⟨Hl, Hcont⟩), Hclose⟩
  · iapply cwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    iapply cpwp_pure_reshape_coind trivial
    isplitr
    · ipureintro; rfl
    · iexact Hinv
  · iapply cwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    hl_pures
    hl_value
    isplitr
    · ipureintro; rfl
    · iexact Hcont

/-- `acquire` spins until the lock is free and then holds the content of the queue
(parameterized coinduction, at its call). -/
theorem acquire_spec (hNS : NSet.Subset (nspace r N) S) :
    invP N (queueBody S D r l c q) ⊢ cwp S (dec D) S hl(v(&acquireV) #l)
      (fun v => iprop(⌜v = hl_val(#())⌝ ∗ queueContent S D r c q)) := by
  iintro #Hinv
  iapply cwp_pcoind (acquireHyp_cpwp hNS)
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- `release` puts the content of the queue back and frees the lock. -/
theorem release_spec (hNS : NSet.Subset (nspace r N) S) :
    invP N (queueBody S D r l c q) ⊢ queueContent S D r c q -∗
      cwp S (dec D) S hl(v(&releaseV) #l) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro #Hinv Hcont
  hl_rec
  imod queueInv_acc hNS $$ Hinv with ⟨(Hl | ⟨Hl, -⟩), Hclose⟩
  · iapply cwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl Hcont]
    · iright
      isplitl [Hl]
      · iexact Hl
      · iexact Hcont
    imodintro
    ipureintro; rfl
  · iapply cwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl Hcont]
    · iright
      isplitl [Hl]
      · iexact Hl
      · iexact Hcont
    imodintro
    ipureintro; rfl

/-- The put permission, from the handle of the queue: acquire, push the task with its resource
and its (pure) membership in the class, release. -/
theorem put_spec (hNS : NSet.Subset (nspace r N) S) :
    isQueue S D r N q ⊢ PutSpec S D q (TaskClass S D r q) := by
  iintro ⟨%l, %c, %hq, #Hinv⟩
  subst hq
  imodintro
  iintro %f %a %P %hTC HP
  hl_rec
  hl_pures
  hl_bind
  iapply cwp_wand
  isplitl []
  · iapply acquire_spec hNS
    iexact Hinv
  iintro %v ⟨%hv, ⟨%ts, Hc, Hts⟩⟩
  subst hv
  hl_pures
  hl_bind
  iapply cwp_load $$ Hc
  iintro Hc
  hl_pures
  hl_bind
  iapply cwp_store $$ Hc
  iintro Hc
  hl_pures
  iapply cwp_wand
  isplitl [Hc Hts HP]
  · iapply release_spec hNS $$ Hinv
    iexists hl_val((&f, &a)) :: ts
    isplitl [Hc]
    · rw [listVal_cons]
      iexact Hc
    isplitl [HP]
    · iexists f, a, P
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; exact hTC
      · iexact HP
    · iexact Hts
  · iintro %v -
    itrivial

variable (S D r q) in
/-- The postcondition of `take`: the queue was empty, or a task `t` comes out with its
resource. -/
abbrev takePost (v : Val) : QProp I U :=
  iprop(⌜v = hl_val(injl(#()))⌝ ∨ ∃ t : Val, ⌜v = hl_val(injr(&t))⌝ ∗ taskRes S D r q t)

/-- `take`: acquire, pop the first task if there is one, release. -/
theorem take_spec (hNS : NSet.Subset (nspace r N) S) :
    isQueue S D r N q ⊢ cwp S (dec D) S hl(v(&takeV) v(&q)) (takePost S D r q) := by
  iintro ⟨%l, %c, %hq, #Hinv⟩
  subst hq
  hl_rec
  hl_pures
  hl_bind
  iapply cwp_wand
  isplitl []
  · iapply acquire_spec hNS
    iexact Hinv
  iintro %v ⟨%hv, ⟨%ts, Hc, Hts⟩⟩
  subst hv
  hl_pures
  hl_bind
  iapply cwp_load $$ Hc
  iintro Hc
  rcases ts with _ | ⟨t, ts⟩
  · rw [listVal_nil]
    hl_pures
    hl_bind
    iapply cwp_wand
    isplitl [Hc Hts]
    · iapply release_spec hNS $$ Hinv
      iexists []
      isplitl [Hc]
      · rw [listVal_nil]
        iexact Hc
      · iexact Hts
    · iintro %v %hv
      subst hv
      hl_pures
      hl_value
      ileft
      ipureintro; rfl
  · rw [listVal_cons]
    icases Hts with ⟨Ht, Hts⟩
    hl_pures
    hl_bind
    iapply cwp_store $$ Hc
    iintro Hc
    hl_pures
    hl_bind
    iapply cwp_wand
    isplitl [Hc Hts]
    · iapply release_spec hNS $$ Hinv
      iexists ts
      isplitl [Hc]
      · iexact Hc
      · iexact Hts
    · iintro %v %hv
      subst hv
      hl_pures
      hl_value
      iright
      iexists t
      isplitr
      · ipureintro; rfl
      · iexact Ht

end Ops

/-! ## Running tasks -/

section Run

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {N : Name → Prop} {q : Val}

variable (S D r N q) in
/-- The coinduction hypothesis of `runTask`: its call, with the handle of the queue. -/
abbrev runHyp : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (S, hl(v(&runTaskV) v(&q)), fun _ => iprop(True))⌝ ∗ isQueue S D r N q)

/-- One run: take a task out (closing the invariant), and run it by its contract at the
hypothesis `runHyp` itself, with the put permission from the handle (`put_spec`). -/
theorem runHyp_cpwp (hNS : NSet.Subset (nspace r N) S) (a : Cfg I U) :
    runHyp S D r N q a ⊢ cpwp S (dec D) (runHyp S D r N q) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hq⟩
  subst ha
  hl_rec
  hl_bind
  iapply cwp_wand
  isplitl []
  · iapply take_spec hNS
    iexact Hq
  iintro %v (%hv | ⟨%t, %hv, ⟨%f, %x, %P, %ht, %hTC, HP⟩⟩)
  · subst hv
    hl_pures
    hl_value
    itrivial
  · subst hv ht
    hl_pures
    iapply (hTC.contract.2 (runHyp S D r N q)) $$ [] [] HP
    · iapply put_spec hNS
      iexact Hq
    · imodintro
      isplitr
      · ipureintro; rfl
      · iexact Hq

/-- Running a task of the queue is safe, from the handle alone: parameterized coinduction
(`cwp_pcoind`) with the hypothesis `runHyp`, the call of `runTask` with the handle. -/
theorem runTask_spec (hNS : NSet.Subset (nspace r N) S) :
    isQueue S D r N q ⊢ cwp S (dec D) S hl(v(&runTaskV) v(&q)) (fun _ => iprop(True)) := by
  iintro #Hq
  iapply cwp_pcoind (runHyp_cpwp hNS)
  isplitr
  · ipureintro; rfl
  · iexact Hq

/-- Resumption in plain form: a task of the class runs safely from its resource and the handle
of the queue. The contract is used at the hypothesis "`cwp` itself" (`cpwp_cwp`), whose instance at
`runTask` is `runTask_spec`. -/
theorem task_run (hNS : NSet.Subset (nspace r N) S) {f a : Val} {P : QProp I U}
    (h : TaskClass S D r q f a P) :
    isQueue S D r N q ⊢ P -∗ cwp S (dec D) S hl(v(&f) v(&a)) (fun _ => iprop(True)) := by
  iintro #Hq HP
  iapply cpwp_cwp
  iapply (h.contract.2 (fun a => cwp S (dec D) a.1 a.2.1 a.2.2)) $$ [] [] HP
  · iapply put_spec hNS
    iexact Hq
  · imodintro
    iapply runTask_spec hNS
    iexact Hq

variable (S D r N q) in
/-- The coinduction hypothesis of the worker: its call, with the handle of the queue. -/
abbrev workerHyp : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (S, hl(v(&workerV) v(&q)), fun _ => iprop(False))⌝ ∗ isQueue S D r N q)

/-- One round of the worker: run a task (`runTask_spec`), then call the worker again. -/
theorem workerHyp_cpwp (hNS : NSet.Subset (nspace r N) S) (a : Cfg I U) :
    workerHyp S D r N q a ⊢ cpwp S (dec D) (workerHyp S D r N q) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hq⟩
  subst ha
  hl_rec
  hl_bind
  iapply cwp_wand
  isplitl []
  · iapply runTask_spec hNS
    iexact Hq
  iintro %v -
  hl_pure_step
  iapply cpwp_pure_reshape_coind trivial
  isplitr
  · ipureintro; rfl
  · iexact Hq

/-- The worker runs the tasks of the queue for ever: it never returns (postcondition `False`)
and is never stuck. -/
theorem worker_spec (hNS : NSet.Subset (nspace r N) S) :
    isQueue S D r N q ⊢ cwp S (dec D) S hl(v(&workerV) v(&q)) (fun _ => iprop(False)) := by
  iintro #Hq
  iapply cwp_pcoind (workerHyp_cpwp hNS)
  isplitr
  · ipureintro; rfl
  · iexact Hq

end Run

/-- Creating a queue: allocate the lock (free) and the cell (the empty list), allocate the lock
invariant (the body depends on the value `q` of the queue, known after the two allocations),
and fork a worker. -/
theorem init_spec {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
    {N : Name → Prop} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) :
    ⊢ cwp S (dec D) S hl(v(&initV) #()) (fun q => isQueue S D r N q) := by
  hl_rec
  hl_pures
  hl_bind
  iapply cwp_alloc
  iintro %c Hc
  hl_bind
  iapply cwp_alloc
  iintro %l Hl
  hl_pures
  imod queueInv_alloc (D := D) (r := r) (l := l) (c := c) (q := hl_val((#l, #c))) hN hNS
    $$ [Hl Hc] with #Hinv
  · iright
    isplitl [Hl]
    · iexact Hl
    · iexists []
      isplitl [Hc]
      · rw [listVal_nil]
        iexact Hc
      · iempintro
  hl_bind
  iapply cwp_fork
  · iapply cwp_wand
    isplitl []
    · iapply worker_spec hNS
      iexists l, c
      isplitr
      · ipureintro; rfl
      · iexact Hinv
    · iintro %v H
      iexfalso
      iexact H
  · hl_pures
    hl_value
    iexists l, c
    isplitr
    · ipureintro; rfl
    · iexact Hinv


/-! ## The boundary: the handle does not fit at the rank of the queue -/

section Boundary

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {N : Name → Prop} {q : Val}

/-- The handle of a queue owns a tag of a name of rank `r`. -/
theorem isQueue_entails_tag :
    isQueue S D r N q ⊢ ∃ (k : IName I) (c : Label I QBase U), ⌜k.1 = r⌝ ∧ Registry.tag k c := by
  iintro ⟨%l, %c, -, Hinv⟩
  icases invP_nspace.1 $$ Hinv with ⟨%i, -, #Ht⟩
  iexists (r, i), _
  isplit
  · ipureintro; rfl
  · iexact Ht

/-- A resource that gives the handle of the queue and holds somewhere does not fit at the rank
`r` of the queue. -/
theorem not_fits_of_entails_isQueue {P : QProp I U} (hP : P ⊢ isQueue S D r N q)
    {w : World I QBase U} (hw : P.holds w) : ¬Fits r P :=
  not_fits_of_entails_exists_tag (hP.trans isQueue_entails_tag) hw

/-- So no such resource is the stored resource of a task of the queue: a task is given the put
permission and `runTask`, never the handle. -/
theorem not_taskClass_of_entails_isQueue {f a : Val} {P : QProp I U}
    (hP : P ⊢ isQueue S D r N q) {w : World I QBase U} (hw : P.holds w) :
    ¬TaskClass S D r q f a P := fun h => not_fits_of_entails_isQueue hP hw h.fits

/-- The handle of a queue holds at the point world of its tag, for a name `i ∈ N`. -/
theorem isQueue_holds_cell {l c : Loc} {i : Name} (hi : N i) :
    (isQueue S D r N hl_val((#l, #c))).holds
      (World.cell r i (Cell.tag (.inl (repr r (queueBody S D r l c hl_val((#l, #c))))))) := by
  refine (?_ : invP N (queueBody S D r l c hl_val((#l, #c))) ⊢ isQueue S D r N hl_val((#l, #c)))
    _ (invP_holds_cell hi)
  iintro #H
  iexists l, c
  isplitr
  · ipureintro; rfl
  · iexact H

/-- The boundary: the handle of a queue (`q = (#l, #c)`, a nonempty namespace) does not fit at
the rank `r` of its invariant (it fits at `Rank.succ r`). -/
theorem not_fits_isQueue {l c : Loc} (hN : ∃ i, N i) :
    ¬Fits r (isQueue S D r N hl_val((#l, #c))) :=
  let ⟨_, hi⟩ := hN
  not_fits_of_entails_isQueue .rfl (isQueue_holds_cell hi)

end Boundary

end TaskQueue
end NoStepIndex

end
