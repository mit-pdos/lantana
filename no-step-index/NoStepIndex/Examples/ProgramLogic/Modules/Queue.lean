import NoStepIndex.Examples.ProgramLogic.Modules.Contracts
import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueKnown

/-! # The queue by knowledge

The implementation of the contracts of a queue
(`NoStepIndex/Examples/ProgramLogic/Modules/Contracts.lean`) by the task queue whose tasks are known
claims (`TaskQueueKnown`, `NoStepIndex/Examples/ProgramLogic/Library/TaskQueueKnown.lean`), at the
HeapLang world of the formula language (`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`). The
implementation of the queue discharges here what the clients and the providers assumed. This module,
the registration rule of `NoStepIndex/Examples/ProgramLogic/Modules/QueueRegistration.lean` and the
links of `NoStepIndex/Examples/ProgramLogic/Modules/QueueLink.lean` are the only places of the
modular development where knowledge and the formula language appear.

**The tasks are claims.** The claim of a task (`task f a`) is about the call `f a`, at the full
mask, with the postcondition `True`; it is the claim of a family of codes (`Encoded.claim`). At a
knowledge `G`, a task is a claim of `G`: `isTask G f a = G (task f a)`. The tasks of the contracts
are those of what is known, `isTask FormulaWorld.known`.

**The invariant is a code.** The body of the lock invariant of the queue `(#l, #c)` at `G`
(`body l c G`) is the lock of `l` over the list in `c`, whose elements are tasks with their claims
of `G` (`TaskQueueKnown.element`). It is written once, as that proposition, by the constructors of
codes: an element is two values of data, a fact and a call leaf (`elementCode`), the content a
list of values, a native points-to of the list and the finite separating conjunction of its
elements (`contentCode`), and the body the lock held or free, two native points-to of the flag,
the content next to the free one (`bodyCode`). Each code has its meaning stated as the
proposition of the layout (`Encoded.stated`): by computation, but for the finite separating
conjunction, whose meaning is the iterated one by `Encoded.bigSep_pred`. Its formula is a name of
rank `0`, and at every global knowledge the name reads as the body: that is the layout of the
queue (`layout`). The handle of a queue `q` is the invariant of that name, for the two cells of
`q` (`isQueue`). No proof below sees the formula.

**The contracts.** At every global knowledge `G` and against every interface, `put` sends a task
of `G` (`sendAt`), and `run` runs the queue given that the tasks of `G` run (`pollAt`); against
the interface of `G`, a task of `G` runs by the licence of `G` (`callAt`). These are what the
registration rule uses. At what is known, against the empty interface (`closedWp`, the weakest
precondition at what is known at the full mask), they give the contracts of the queue with the
tasks `isTask FormulaWorld.known` (`send`, `poll`, `call`), and `init` creates a queue
(`start`).

| Statement | Here |
|---|---|
| the claim of a task, and the tasks at a knowledge | `task`, `isTask` |
| the body of the invariant of a queue | `body` |
| its code: an element, the content, the body | `elementCode`, `contentCode`, `bodyCode` |
| the code is a layout of the queue by knowledge | `layout` |
| the handle of a queue; the weakest precondition at what is known | `isQueue`, `closedWp` |
| `put`, `run` and a task at every global knowledge | `sendAt`, `pollAt`, `callAt` |
| the contracts `Start`, `Send`, `Poll`, `Call` at what is known | `start`, `send`, `poll`, `call` |
| the main program of the queue by knowledge is safe at this layout | `main_safe` | -/

noncomputable section

namespace NoStepIndex
namespace Modules.Queue
open Formula FormulaWorld
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals
open TaskQueue (putV runTaskV initV listVal)
open TaskQueueKnown (Layout element)
open Lock (lockBody)
open LockedQueue (content)

/-! ## The tasks and the invariant -/

/-- The claim of a task: the call `f a` at the full mask, with the postcondition `True`. -/
abbrev task (f a : Val) : C :=
  Encoded.claim (L := level) full hl(v(&f) v(&a)) (fun _ => Encoded.fact True)

/-- The tasks at the knowledge `G`: `isTask G f a` is the claim of `G` that `f a` is a task. -/
abbrev isTask (G : Know) : Task Logic := fun f a => G (task f a)

/-- The body of the lock invariant of the queue `(#l, #c)` at the knowledge `G`: the lock of `l`
over the list in `c`, whose elements are tasks with their claims of `G`. -/
abbrev body (l c : Loc) (G : Know) : Logic :=
  lockBody l (content (element G task) c)

/-- The code of an element of the queue: two values `f` and `a`, the fact that the element is the
pair of them, and the call leaf of the task `task f a`. Its meaning is stated: the element of the
layout (`TaskQueueKnown.element`). -/
abbrev elementCode (t : Val) : Encoded level :=
  (Encoded.existsData fun f : Val => Encoded.existsData fun a : Val =>
    (Encoded.fact (t = hl_val((&f, &a)))).sep (Encoded.call (task f a))).stated
    fun G => element G task t

/-- The code of the content of the queue: a list in the cell `c`, a native points-to, and the
separating conjunction of the codes of its elements. Its meaning is stated: the content of the
layout (`LockedQueue.content`), equal to the computed one by the meaning of a finite separating
conjunction (`Encoded.bigSep_pred`). -/
abbrev contentCode (c : Loc) : Encoded level :=
  (Encoded.existsData fun ts : List Val =>
    (pt c (listVal ts)).sep (Encoded.bigSep elementCode ts)).stated
    (fun G => content (element G task) c)
    (funext fun G => by
      simp only [Encoded.existsData_pred, Encoded.sep_pred, Encoded.bigSep_pred]
      rfl)

/-- **The code of the body of the invariant** of the queue `(#l, #c)`: the lock held, or free next
to the content of the queue. Its meaning is stated: the body (`body`). -/
abbrev bodyCode (l c : Loc) : Encoded level :=
  ((pt l hl_val(#true)).disj ((pt l hl_val(#false)).sep (contentCode c))).stated (body l c)

/-- **The code is a layout of the queue by knowledge**: the claim of a task is about its call, at
the domain and the postcondition `True`, and at every global knowledge the name of the formula of
the code reads as the body of the invariant (`Level.interp_self`, `Encoded.read`). -/
theorem layout (l c : Loc) : Layout claims domain 0 (bodyCode l c).form l c task where
  mask _ _ := rfl
  expr _ _ := rfl
  post _ _ _ := rfl
  read G hG := (level.interp_self G _).trans ((bodyCode l c).read G hG)

/-- The handle of a queue: `q` is a pair of cells `(#l, #c)`, with the invariant of the code of
their body. -/
abbrev isQueue (q : Val) : Logic :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ (bodyCode l c).handle NSet.univ)

/-- The program logic of the queue: the weakest precondition at what is known, at the full mask
(`wp full`), against the empty interface. -/
abbrev closedWp : Wp Logic := plainWp domain (claims.dec FormulaWorld.known) ∅

/-! ## The operations at every global knowledge -/

section Global
variable {G : Know}

/-- **`put` at a global knowledge** `G`, against every interface: the task goes into the queue
with its claim of `G` (`Layout.submitG`). -/
theorem sendAt (hG : Global G) (J : Iface Logic (IName Ordinal.{0}) Exp Val) :
    Send (plainWp domain (claims.dec G) J) isQueue (isTask G) putV where
  send q f a Φ := by
    iintro ⟨#Hq, Ht, HΦ⟩
    icases Hq with ⟨%l, %c, %hq, #Hinv⟩
    subst hq
    unfold plainWp
    iapply (layout l c).submitG hG (sub _) (f := f) (a := a)
    isplitl []
    · iexact Hinv
    isplitl [Ht]
    · iexact Ht
    · iexact HΦ

/-- **`run` at a global knowledge** `G`, against every interface at which the tasks of `G` run:
take a task out and run it (`Layout.runG`). -/
theorem pollAt (hG : Global G) (J : Iface Logic (IName Ordinal.{0}) Exp Val)
    (call : Call (plainWp domain (claims.dec G) J) (isTask G)) :
    Poll (plainWp domain (claims.dec G) J) isQueue runTaskV where
  poll q := by
    iintro #Hq
    icases Hq with ⟨%l, %c, %hq, #Hinv⟩
    subst hq
    unfold plainWp
    iapply (layout l c).runG hG (sub _) call.call
    iexact Hinv

/-- **A task of a knowledge `G` runs** against the interface of `G`, by its licence
(`Claims.pwp_of_claim`). -/
theorem callAt (G : Know) : Call (plainWp domain (claims.dec G) (claims.iface ∅ G)) (isTask G) where
  call f a :=
    Claims.pwp_of_claim (A := claims) (S := domain) (J := ∅) (G := G) (c := task f a) rfl

end Global

/-! ## The contracts at what is known -/

/-- **Creating a queue** at what is known: `init` allocates the two cells and the handle, forks
the worker, and returns the queue (`TaskQueueKnown.init`, at the layout of every pair of
cells). -/
theorem start : Start closedWp isQueue initV where
  start Φ := by
    refine Entails.trans ?_ (TaskQueueKnown.init (mk := fun l c => (bodyCode l c).form) layout
      (sub _) NSet.infinite_univ (Φ := Φ))
    iintro HΦ %l %c #Hq
    iapply HΦ
    imodintro
    iexists l, c
    isplitl []
    · ipureintro; rfl
    · iexact Hq

/-- **A task runs** at what is known: a known claim gives the weakest precondition at what is
known (`Encoded.execute`). -/
theorem call : Call closedWp (isTask FormulaWorld.known) where
  call f a := Encoded.execute (L := level) full hl(v(&f) v(&a)) (fun _ => Encoded.fact True)

/-- **Putting a task** at what is known: `sendAt` at what is known, a global knowledge. -/
theorem send : Send closedWp isQueue (isTask FormulaWorld.known) putV := sendAt level.global_known ∅

/-- **Running a queue** at what is known: `pollAt` at what is known, where the tasks run by
`call`. -/
theorem poll : Poll closedWp isQueue runTaskV := pollAt level.global_known ∅ call

/-- **The main program of the queue by knowledge is safe** at this layout, from the empty heap
(`TaskQueueKnown.main_safe`). -/
theorem main_safe (es : List Exp) (σ : State)
    (hsteps : ([TaskQueueKnown.mainE], (default : State)) -·->ₜₚ* (es, σ)) :
    ∀ t ∈ es, NotStuck (t, σ) :=
  TaskQueueKnown.main_safe (mk := fun l c => (bodyCode l c).form) layout (sub _)
    NSet.infinite_univ es σ hsteps

end Modules.Queue
end NoStepIndex

end
