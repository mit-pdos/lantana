import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueClient
import NoStepIndex.ProgramLogic.Knowledge.Claims

/-! # A task queue whose tasks are known claims

The task queue of `NoStepIndex/Examples/ProgramLogic/Library/TaskQueueCode.lean` (`putV`, `takeV`,
`runTaskV`, `workerV`, `initV`, on the spin lock of
`NoStepIndex/Examples/ProgramLogic/Library/Lock.lean`) for any family of claims `A`
(`NoStepIndex/ProgramLogic/Knowledge/Claims.lean`): an element of the queue is a task `(f, a)` with
a claim of the knowledge about the call `f a`, and a task is put into the queue with its claim. This
is the first task queue of the prototype whose tasks are known claims, and in it **a task can own
the handle of its own queue**.

**The layout.** The queue is generic in the claims and in its invariant. A *layout*
(`Layout A S r u l c key`) of the queue `(#l, #c)` says that the claim `key f a` is about the
expression `f a`, at the mask `S` and the postcondition `True`, and that the decoder at every
global knowledge `G` reads the name `u` of rank `r` as the body of the lock invariant over the
content of the queue, whose elements are the claims of `G` (`element G key`):

    element G key t     :=  ∃ f a, ⌜t = (f, a)⌝ ∗ G (key f a)
    A.dec G ⟨r, .inr u⟩  =  lockBody l (content (element G key) c)

The handle of the queue is the invariant of the name `u` (`invU N r u`). At every such decoder it
is an accessor of the lock (`Lock.Access.of_invU`), so `put` and `take` are those of the queue on
a lock (`LockedQueue.gwp_put`, `LockedQueue.gwp_take`), with the lock callable by the handle
(`Lock.Access.callable`) and no second proof of the lock.

**The tasks own the handle.** The body of the lock invariant holds claims of the knowledge, not
propositions of the rank `r`. So the claim of a task can be proved from the handle of its queue, and
the task, put into that queue, carries the handle: `forever` puts itself back into its queue,
`counter` puts itself back with the handle and a private cell, `helper` and `helper2` run other
tasks of their queue (the tasks `forever`, `helper` and `helper2` are those of
`NoStepIndex/Examples/ProgramLogic/Library/TaskQueueClient.lean`). In the queues of
`NoStepIndex/Examples/ProgramLogic/Library/TaskQueue.lean` and
`NoStepIndex/Examples/ProgramLogic/Stored/TaskQueueFloor.lean` an element is a judgment, or its
floor, at the rank of the queue, which the handle does not fit (`LockedQueue.not_fits_isQueue`): a
task reaches its own queue through the interface of the queue, linked afterwards. In the queue of
`NoStepIndex/Examples/ProgramLogic/Tokens/TokenQueue.lean` an element is a token of a table of
closures: a task may hold the handle of its queue, and its judgment is in the master invariant of
the table.

**At a global knowledge, and at what is known.** At a global knowledge `G`, a task is put with
its claim of `G` (`Layout.submitG`), against every interface and at all hypotheses, and run by
any rule that runs the claims of `G` (`Layout.runG`): in the judgment relative to `G`, by the
licence of `G` (`Layout.run_relative`, `Claims.pwp_of_claim`), and at what is known against the
empty interface (`Layout.run`, `Claims.known_pwp`). The claim of a task is introduced at every
global knowledge after the β-step of its call (`Claims.known_fix_pure_step`,
`Claims.known_intro_pure_step`), and the queue at what is known is a closed program.

| Statement | What it states |
|---|---|
| `put_spec`, `take_spec` | `put`, `take` by the handle `invU N r u`, where `u` reads as the lock |
| `queue_alloc` | the handle, from the free lock and the empty list |
| `Layout.submitG` | `put` of a task with its claim, at a global knowledge |
| `Layout.submit` | `put` of a task with its known claim, at what is known |
| `Layout.runG` | `runTask` at a global knowledge, from a rule that runs its claims |
| `Layout.run_relative` | `runTask` at a global knowledge, against the interface of the knowledge |
| `Layout.run` | `runTask` at what is known, against the empty interface |
| `Layout.forever` | `forever q` is known, from the handle (coinduction for one claim) |
| `Layout.helper`, `Layout.helper2` | `helper q` and `helper2 q` are known, from the handle |
| `Layout.counter` | `counter ((q, x))` is known, from the handle and the cell `x` |
| `Layout.worker` | the worker at what is known (coinduction of the judgment) |
| `init` | `init #()` returns a queue with its handle, for a layout of every pair of cells |
| `main_spec` | a main program with `counter` and `helper2` is a closed program |
| `main_safe` | it is safe from the empty heap |

The setting is that of `NoStepIndex/Examples/ProgramLogic/Library/TaskQueueCode.lean`: the
propositions `QProp I B GF` at ranks in any universe, over any base `B` that has a heap, with the
family of claims over the labels `Label I B GF U`; the closed-world statement fixes a base that is
the heap and any other component. Safety only (partial `pwp`): the worker may run for ever, and
nothing says that it runs a task. -/

noncomputable section

namespace NoStepIndex
namespace TaskQueueKnown
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QProp Cfg QIface putV takeV runTaskV workerV initV listVal foreverV helperV
  helper2V)
open Lock (lockBody)
open LockedQueue (content takePost)

universe u w

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]
  {S E : NSet (IName I)} {r : I} {u : U (Carrier B GF r)} {N : Name → Prop} {l c : Loc}

/-! ## The queue on a lock in the invariant of a name -/

section Name

variable {d : Label I B GF U → QProp I B GF} {T : Val → QProp I B GF} {J : QIface I B GF}
  {X Y : Cfg I B GF → QProp I B GF} {Φ : Val → QProp I B GF}

/-- **`put`** by the handle `invU N r u`, at a decoder that reads `u` as the lock invariant of the
queue `(#l, #c)` whose elements satisfy `T`, over every domain and at every mask that contain its
names, against every interface and at all hypotheses (`LockedQueue.gwp_put`, the lock callable by
the handle, `Lock.Access.of_invU`). -/
theorem put_spec (he : d ⟨r, .inr u⟩ = lockBody l (content T c))
    (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) {t : Val} :
    iprop(invU N r u ∗ T t ∗ Φ hl_val(#())) ⊢
      gwp S d J X Y E hl(v(&putV) v(&hl_val((#l, #c))) v(&t)) Φ :=
  LockedQueue.gwp_put (Lock.Access.of_invU he hNS).callable hNE

/-- **`take`** by the handle `invU N r u`, at a decoder that reads `u` as the lock invariant of
the queue (`LockedQueue.gwp_take`). -/
theorem take_spec (he : d ⟨r, .inr u⟩ = lockBody l (content T c))
    (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    iprop(invU N r u ∗ ∀ v, takePost T v -∗ Φ v) ⊢
      gwp S d J X Y E hl(v(&takeV) v(&hl_val((#l, #c)))) Φ :=
  LockedQueue.gwp_take (Lock.Access.of_invU he hNS).callable hNE

/-- **The allocation** of the handle `invU N r u`, at a decoder that reads `u` as the lock
invariant of the queue: from the free lock cell and the cell of the empty list, whatever the
elements (`Lock.lockInvU_alloc` over the empty content). -/
theorem queue_alloc (he : d ⟨r, .inr u⟩ = lockBody l (content T c))
    (hNS : NSet.Subset (nspace r N) S) (hN : NSet.Infinite N) :
    iprop(l ↦ hl_val(#false) ∗ c ↦ listVal []) ⊢ fupd S d E E (invU N r u) := by
  iintro ⟨Hl, Hc⟩
  iapply Lock.lockInvU_alloc he hN hNS
  isplitl [Hl]
  · iexact Hl
  · iexists []
    isplitl [Hc]
    · iexact Hc
    · iempintro

end Name

/-! ## Tasks as known claims -/

variable {C : Type w} {A : Claims (QProp I B GF) (IName I) (Label I B GF U) Exp Val C}
  {key : Val → Val → C}

/-- An element of the queue at the knowledge `G`: a task `(f, a)` with the claim `key f a` of
`G`. -/
abbrev element (G : C → QProp I B GF) (key : Val → Val → C) (t : Val) : QProp I B GF :=
  iprop(∃ f a : Val, ⌜t = hl_val((&f, &a))⌝ ∗ G (key f a))

/-- A *layout* of the queue `(#l, #c)` for the family of claims `A` over the domain `S`: the claim
`key f a` is about `f a`, at the mask `S` and the postcondition `True`, and at every global
knowledge `G` the decoder reads the name `u` of rank `r` as the lock invariant of the queue whose
elements are the claims of `G`. -/
structure Layout (A : Claims (QProp I B GF) (IName I) (Label I B GF U) Exp Val C)
    (S : NSet (IName I)) (r : I) (u : U (Carrier B GF r)) (l c : Loc)
    (key : Val → Val → C) : Prop where
  /-- The mask of a task's claim is the domain. -/
  mask : ∀ f a, A.mask (key f a) = S
  /-- The claim of the task `(f, a)` is about the call `f a`. -/
  expr : ∀ f a, A.expr (key f a) = hl(v(&f) v(&a))
  /-- The postcondition of a task's claim is `True`. -/
  post : ∀ G f a, A.post G (key f a) = fun _ => iprop(True)
  /-- At every global knowledge, the name `u` reads as the lock invariant of the queue. -/
  read : ∀ G, A.Global S ∅ G →
    A.dec G ⟨r, .inr u⟩ = lockBody l (content (element G key) c)

/-- A task that owns a private counter cell `x` and the queue `q`, in its argument `(q, x)`: it
bumps the counter and puts itself back into the queue. -/
def counterV : Val :=
  hl_val(rec f p := snd(p) ← !snd(p) + #1; v(&putV) (fst(p)) (f, p))

/-- The argument of `counter` for the queue `(#l, #c)` and the cell `x`. -/
abbrev counterArg (l c x : Loc) : Val := hl_val(((#l, #c), #x))

namespace Layout

variable (h : Layout A S r u l c key)
include h

/-- The handle of the queue, allocated at what is known (`queue_alloc`). -/
theorem alloc (hNS : NSet.Subset (nspace r N) S) (hN : NSet.Infinite N) :
    iprop(l ↦ hl_val(#false) ∗ c ↦ listVal []) ⊢
      fupd S (A.dec (A.known S ∅)) E E (invU N r u) :=
  queue_alloc (h.read _ Claims.global_known) hNS hN

/-- **Putting a task**, at every global knowledge `G`, against every interface and at all
hypotheses: the handle, the claim of `G` of the task, and the postcondition. -/
theorem submitG {G : C → QProp I B GF} (hG : A.Global S ∅ G)
    (hNS : NSet.Subset (nspace r N) S)
    {J : QIface I B GF} {X Y : Cfg I B GF → QProp I B GF}
    {f a : Val} {Φ : Val → QProp I B GF} :
    iprop(invU N r u ∗ G (key f a) ∗ Φ hl_val(#())) ⊢
      gwp S (A.dec G) J X Y S hl(v(&putV) v(&hl_val((#l, #c))) v((&f, &a))) Φ := by
  iintro ⟨#Hq, Ht, HΦ⟩
  iapply put_spec (h.read G hG) hNS hNS
  isplitl []
  · iexact Hq
  isplitr [HΦ]
  · iexists f, a
    isplitr
    · ipureintro; rfl
    · iexact Ht
  · iexact HΦ

/-- Putting a task at what is known, against the empty interface: the task brings its known
claim. -/
theorem submit (hNS : NSet.Subset (nspace r N) S)
    {f a : Val} {Φ : Val → QProp I B GF} :
    iprop(invU N r u ∗ A.known S ∅ (key f a) ∗ Φ hl_val(#())) ⊢
      pwp S (A.dec (A.known S ∅)) ∅ ⊥ S hl(v(&putV) v(&hl_val((#l, #c))) v((&f, &a))) Φ :=
  h.submitG Claims.global_known hNS

/-- **Running a task**, at every global knowledge `G`, against an interface `J` at which every
claim of `G` of a task runs (`hrun`): take a task out (the lock is released before it runs) and
run its claim. -/
theorem runG {G : C → QProp I B GF} (hG : A.Global S ∅ G)
    (hNS : NSet.Subset (nspace r N) S) {J : QIface I B GF}
    (hrun : ∀ f a, G (key f a) ⊢
      pwp S (A.dec G) J ⊥ S hl(v(&f) v(&a)) (fun _ => iprop(True))) :
    invU N r u ⊢ pwp S (A.dec G) J ⊥ S hl(v(&runTaskV) v(&hl_val((#l, #c))))
      (fun _ => iprop(True)) := by
  iintro #Hq
  hl_rec
  hl_bind
  iapply take_spec (h.read G hG) hNS hNS
  isplitl []
  · iexact Hq
  iintro %v (%hv | ⟨%t, %hv, ⟨%f, %a, %ht, Hwp⟩⟩)
  · subst hv
    hl_pures
    hl_value
    itrivial
  · subst hv ht
    hl_pures
    iapply hrun $$ Hwp

/-- Running a task at every global knowledge `G`, in the judgment relative to `G` (against the
interface of the knowledge): a claim of `G` runs by the licence of `G` (`Claims.pwp_of_claim`). -/
theorem run_relative {G : C → QProp I B GF} (hG : A.Global S ∅ G)
    (hNS : NSet.Subset (nspace r N) S) :
    invU N r u ⊢ pwp S (A.dec G) (A.iface ∅ G) ⊥ S
      hl(v(&runTaskV) v(&hl_val((#l, #c)))) (fun _ => iprop(True)) := by
  refine h.runG hG hNS fun f a => ?_
  have hv : toVal (A.expr (key f a)) = none := by rw [h.expr]; rfl
  have ht := Claims.pwp_of_claim (S := S) (J := ∅) (G := G) hv
  rw [h.mask, h.expr, h.post] at ht
  exact ht

/-- **Running a task at what is known**, against the empty interface: a known claim is a weakest
precondition (`Claims.known_pwp`). -/
theorem run (hNS : NSet.Subset (nspace r N) S) :
    invU N r u ⊢ pwp S (A.dec (A.known S ∅)) ∅ ⊥ S
      hl(v(&runTaskV) v(&hl_val((#l, #c)))) (fun _ => iprop(True)) := by
  refine h.runG Claims.global_known hNS fun f a => ?_
  have ht := Claims.known_pwp (A := A) (S := S) (J := ∅) (c := key f a)
  rw [h.mask, h.expr, h.post] at ht
  exact ht

/-- **A task that owns the handle of its queue.** `forever` at the queue is known, from the
handle: after the β-step of its call it puts itself back, with the handle, as a claim of the
global knowledge (coinduction for one claim, `Claims.known_fix_pure_step`). -/
theorem forever (hNS : NSet.Subset (nspace r N) S) :
    invU N r u ⊢ A.known S ∅ (key foreverV hl_val((#l, #c))) := by
  refine A.known_fix_pure_step
    (e' := hl(v(&putV) v(&hl_val((#l, #c))) (v(&foreverV), v(&hl_val((#l, #c))))))
    ?_ fun G hG hself => ?_
  · rw [h.expr]
    exact PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial
  rw [h.mask, h.post]
  iintro #Hq
  hl_pures
  iapply h.submitG hG hNS
  isplitl []
  · iexact Hq
  isplitl []
  · iapply hself $$ Hq
  · itrivial

/-- `helper` at the queue is known, from the handle: after the β-step it runs a task of the queue
in the judgment relative to the global knowledge (`run_relative`). -/
theorem helper (hNS : NSet.Subset (nspace r N) S) :
    invU N r u ⊢ A.known S ∅ (key helperV hl_val((#l, #c))) := by
  refine A.known_intro_pure_step
    (e' := hl(v(&runTaskV) v(&hl_val((#l, #c))))) ?_ fun G hG => ?_
  · rw [h.expr]
    exact PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial
  rw [h.mask, h.post]
  exact h.run_relative hG hNS

/-- `helper2` at the queue is known, from the handle: it runs two tasks of the queue, the first
not in tail position. -/
theorem helper2 (hNS : NSet.Subset (nspace r N) S) :
    invU N r u ⊢ A.known S ∅ (key helper2V hl_val((#l, #c))) := by
  refine A.known_intro_pure_step
    (e' := hl(v(&runTaskV) v(&hl_val((#l, #c))); v(&runTaskV) v(&hl_val((#l, #c)))))
    ?_ fun G hG => ?_
  · rw [h.expr]
    exact PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial
  rw [h.mask, h.post]
  iintro #Hq
  hl_bind
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply h.run_relative hG hNS $$ Hq
  iintro %v -
  hl_pures
  iapply h.run_relative hG hNS $$ Hq

/-- **A task with a private cell that owns the handle.** `counter` at `((q, x))` is known, from
the handle and the counter cell `x`: it bumps the counter and puts itself back with both (the
coinduction hypothesis is used at the handle and the updated cell). -/
theorem counter (hNS : NSet.Subset (nspace r N) S) (x : Loc) :
    iprop(invU N r u ∗ ∃ m : Int, x ↦ hl_val(#m)) ⊢
      A.known S ∅ (key counterV (counterArg l c x)) := by
  refine A.known_fix_pure_step
    (e' := hl(snd(v(&(counterArg l c x))) ← !snd(v(&(counterArg l c x))) + #1;
      v(&putV) (fst(v(&(counterArg l c x)))) (v(&counterV), v(&(counterArg l c x)))))
    ?_ fun G hG hself => ?_
  · rw [h.expr]
    exact PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial
  rw [h.mask, h.post]
  iintro ⟨#Hq, %m, Hx⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hx
  iintro Hx
  hl_pures
  hl_bind
  iapply gwp_store $$ Hx
  iintro Hx
  hl_pures
  iapply h.submitG hG hNS (f := counterV) (a := counterArg l c x)
  isplitl []
  · iexact Hq
  isplitl [Hx]
  · iapply hself
    isplitl []
    · iexact Hq
    · iexists m + 1
      iexact Hx
  · itrivial

/-- **The worker** at what is known, against the empty interface: it runs the tasks of the queue
for ever (coinduction of the judgment, `gwp_cofix_indexed`, independent of the coinductions of
the claims). -/
theorem worker (hNS : NSet.Subset (nspace r N) S) :
    invU N r u ⊢ pwp S (A.dec (A.known S ∅)) ∅ ⊥ S
      hl(v(&workerV) v(&hl_val((#l, #c)))) (fun _ => iprop(True)) := by
  refine gwp_cofix_indexed (A := Unit) (I := fun _ => invU N r u) (E := fun _ => S)
    (e := fun _ => hl(v(&workerV) v(&hl_val((#l, #c))))) (Φ := fun _ _ => iprop(True))
    (fun g' _ hg _ => ?_) ()
  show invU N r u ⊢ pwp S (A.dec (A.known S ∅)) ∅ g' S
    hl(v(&workerV) v(&hl_val((#l, #c)))) (fun _ => iprop(True))
  iintro #Hq
  hl_rec
  hl_bind
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply h.run hNS $$ Hq
  iintro %v -
  hl_pure_step
  iapply pwp_pure_reshape_coind trivial
  hl_norm
  iapply hg ()
  iexact Hq

end Layout

/-! ## Creating a queue, and a closed program -/

variable {mk : Loc → Loc → U (Carrier B GF r)}

/-- **`init`** at what is known, for a layout of every pair of cells (the name of the invariant
`mk l c` depends on the cells): allocate the two cells, then the handle (`Layout.alloc`), fork the
worker (`Layout.worker`) and return the queue with its handle. -/
theorem init (layouts : ∀ l c, Layout A S r (mk l c) l c key)
    (hNS : NSet.Subset (nspace r N) S) (hN : NSet.Infinite N)
    {Φ : Val → QProp I B GF} :
    iprop(∀ l : Loc, ∀ c : Loc, invU N r (mk l c) -∗ Φ hl_val((#l, #c))) ⊢
      pwp S (A.dec (A.known S ∅)) ∅ ⊥ S hl(v(&initV) #()) Φ := by
  iintro H
  hl_rec
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  have h := layouts l c
  imod h.alloc (E := S) hNS hN $$ [Hl Hc] with #Hq
  · isplitl [Hl]
    · iexact Hl
    · rw [TaskQueue.listVal_nil]
      iexact Hc
  iapply pwp_fork_hyp_reshape $$ []
  · iright
    iapply h.worker hNS $$ Hq
  hl_pures
  hl_value
  iapply H $$ Hq

/-- A main program: create a queue, put `counter` with a fresh cell and `helper2`, and run a task.
The worker and the main thread compete for the tasks; `counter` carries its cell and the handle
every time it runs, and `helper2` runs two tasks of its own queue. -/
def mainE : Exp :=
  hl(let q := v(&initV) #(); let x := ref(#0);
    v(&putV) q (v(&counterV), (q, x));
    v(&putV) q (v(&helper2V), q);
    v(&runTaskV) q)

/-- **The main program is a closed program** at what is known, for a layout of every pair of
cells: the tasks are put with their known claims (`Layout.counter`, `Layout.helper2`). -/
theorem main_spec (layouts : ∀ l c, Layout A S r (mk l c) l c key)
    (hNS : NSet.Subset (nspace r N) S) (hN : NSet.Infinite N) :
    ⊢ pwp S (A.dec (A.known S ∅)) ∅ ⊥ S mainE (fun _ => iprop(True)) := by
  unfold mainE
  hl_bind
  iapply init layouts hNS hN
  iintro %l %c #Hq
  have h := layouts l c
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %x Hx
  hl_pures
  iapply pwp_seq
  iapply h.submit hNS (f := counterV) (a := counterArg l c x)
  isplitl []
  · iexact Hq
  isplitl [Hx]
  · iapply h.counter hNS x
    isplitl []
    · iexact Hq
    · iexists (0 : Int)
      iexact Hx
  hl_pures
  iapply pwp_seq
  iapply h.submit hNS (f := helper2V) (a := hl_val((#l, #c)))
  isplitl []
  · iexact Hq
  isplitl []
  · iapply h.helper2 hNS $$ Hq
  hl_pures
  iapply h.run hNS $$ Hq

/-- **The closed world.** From the empty heap, no thread of a reachable configuration of the main
program is stuck (`pwp_adequacy_heap`), for any family of claims with a layout of every pair of
cells, over a base that is the heap and any other component. -/
theorem main_safe {B₀ : Type} [UCMRA B₀]
    {A : Claims (QProp I (HeapCam Loc (Option Val) × B₀) GF) (IName I)
      (Label I (HeapCam Loc (Option Val) × B₀) GF U) Exp Val C}
    {mk : Loc → Loc → U (Carrier (HeapCam Loc (Option Val) × B₀) GF r)}
    (layouts : ∀ l c, Layout A S r (mk l c) l c key)
    (hNS : NSet.Subset (nspace r N) S) (hN : NSet.Infinite N)
    (es : List Exp) (σ : State) (hsteps : ([mainE], (default : State)) -·->ₜₚ* (es, σ)) :
    ∀ t ∈ es, NotStuck (t, σ) :=
  (pwp_adequacy_heap (S := S) (d := A.dec (A.known S ∅)) (φ := fun _ => True)
    (main_spec layouts hNS hN) es σ hsteps).1

end TaskQueueKnown
end NoStepIndex

end
