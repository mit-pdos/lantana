import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.Model.Heap.HeapTower
import NoStepIndex.ProgramLogic.Level.Level
import NoStepIndex.HeapLang.Adequacy
import NoStepIndex.Model.Tokens.RegCam

/-! # The code of the task queue, and the setting of the examples

The programs of the task queue of `Examples/ProgramLogic/Library/TaskQueue.lean` and of the spin lock of
`Examples/ProgramLogic/Library/Lock.lean`, which share `acquire` and `release` (HeapLang; the queue is
`q = (lock, cell)`, the cell holds a functional list, LIFO):

    acquire  := rec loop l := if xchg(l, #true) then loop l else #()           -- spin lock
    release  := λ l, l ← #false
    put      := λ q t, acquire (fst q); snd q ← injr (t, !(snd q)); release (fst q)
    take     := λ q, acquire (fst q);
                  match !(snd q) with
                  | injl _ => release (fst q); injl #()
                  | injr p => snd q ← snd p; release (fst q); injr (fst p)
    runTask  := λ q, match take q with injl _ => #() | injr t => (fst t) (snd t)
    worker   := rec loop q := runTask q; loop q
    init     := λ _, let q := (ref #false, ref (injl #())); fork (worker q); q
    noop     := λ _, #()                                                     -- a task

(`acquireV`, `releaseV`, `putV`, `takeV`, `runTaskV`, `workerV`, `initV`, `noopV`; the list value
of a list of tasks is `listVal`.)

**The setting** of the examples of the queue and of the lock: the propositions `QProp I B GF` of
the tower at any rank type `I`, in any universe (the natural numbers, or the ordinals of
`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`), over any base `B` that has a heap
(`HeapIn Loc (Option Val) B`), with any ghost state `GF` that has invariants over a signature `U`;
the configurations `Cfg` of the weakest precondition, and the interfaces `QIface`. The closed
developments that end in adequacy fix the base `QBase`: the heap, and a registry of instances
whose data are values.

**The specification of a task** `(f, a)` against an ambient interface `J`, at the rank `r` of a
queue that stores it: the judgment of `f a` at the level `r`, at the mask `cut r`, against `J`
(`taskWp r J f a`). It fits at `r` as soon as `J` preserves fitting at `r` (`fits_taskWp`, by
`fits_pwpAt`), so an invariant of rank `r` stores it as it is; instance search ranks it
(`hasRank_taskWp`), and so the content of a queue and the body of its lock invariant. The task
`noop` meets it against every interface (`noop_taskWp`). -/

noncomputable section

namespace NoStepIndex
namespace TaskQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation

universe u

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

/-- The task that does nothing. -/
def noopV : Val := hl_val(λ _, #())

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

/-- The base of the closed developments of the examples: the heap, and the registry of instances
whose data are values (`RegCam Val`, the tokens of
`Examples/ProgramLogic/Static/TaskQueueStatic.lean`). -/
abbrev QBase : Type := HeapCam Loc (Option Val) × RegCam Val

/-- The propositions: the tower at the rank type `I`, in any universe, over the base `B`, with the
ghost state `GF`. An example takes any base with the components it uses (a heap; tokens), and any
`GF` that has invariants over a signature `U` (any: the invariants of the queue and of the lock
are native). -/
abbrev QProp (I : Type u) [Rank I] (B : Type) [UCMRA B] (GF : Type u → Type u)
    [∀ X, UCMRA (GF X)] : Type u := IProp I B GF

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]

/-- A configuration of the weakest precondition: a mask, an expression, a postcondition. -/
abbrev Cfg (I : Type u) [Rank I] (B : Type) [UCMRA B] (GF : Type u → Type u)
    [∀ X, UCMRA (GF X)] : Type u :=
  NSet (IName I) × Exp × (Val → QProp I B GF)

/-- An interface of the programs of the examples: the operations of the components that a client
uses without implementing them. -/
abbrev QIface (I : Type u) [Rank I] (B : Type) [UCMRA B] (GF : Type u → Type u)
    [∀ X, UCMRA (GF X)] : Type u :=
  Iface (QProp I B GF) (IName I) Exp Val

/-! ## The specification of a task -/

section Task

variable [LabelGS I B GF U] {r : I} {J : QIface I B GF}

variable (r) in
/-- The specification of a task `(f, a)` against the ambient interface `J`: the judgment of `f a`
at the level `r`, at the mask `cut r`, against `J`. -/
abbrev taskWp (J : QIface I B GF) (f a : Val) : QProp I B GF :=
  pwpAt r J ⊥ (cut r) hl(v(&f) v(&a)) (fun _ => iprop(True))

/-- The specification of a task against an ambient interface that preserves fitting at the rank
`r` of the queue fits at `r`: it can be stored in the lock invariant, although the task may call
`put` and `runTask`, whose implementations open that invariant. -/
theorem fits_taskWp [J.FitsAt r] (f a : Val) : Fits r (taskWp r J f a) :=
  fits_pwpAt (fun σ => fits_heapInterp r (heapOf σ)) (fun _ => fits_true r)
    (NSet.Subset.refl _) (fun _ => fits_true r)

/-- The specification of a task has the rank `r` of the queue, for an ambient interface that
preserves fitting at `r` (`fits_taskWp`). So instance search ranks what is built from tasks: the
resource of a queued task, the content of a queue (at `r`) and the body of its lock invariant. -/
instance hasRank_taskWp [J.FitsAt r] (f a : Val) : HasRank (taskWp r J f a) r :=
  ⟨fits_taskWp f a⟩

/-- The task `noop` meets the specification of a task against every interface. -/
theorem noop_taskWp {a : Val} : ⊢ taskWp r J noopV a := by
  hl_rec
  hl_value
  itrivial

end Task

end TaskQueue
end NoStepIndex

end
