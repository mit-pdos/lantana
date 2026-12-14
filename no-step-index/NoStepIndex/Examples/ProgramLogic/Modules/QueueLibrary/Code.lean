import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.Model.Heap.HeapTower
import NoStepIndex.Model.InvTower.Registry

/-! # The code of the task queue, and its setting

The programs of the task queue under the queue by knowledge
(`Examples/ProgramLogic/Modules/Queue.lean`) and of its spin lock (HeapLang; the queue is
`q = (lock, cell)`, the cell holds a functional list, LIFO), and the list value `listVal` of a list
of tasks:

    acquire  := rec loop l := if xchg(l, #true) then loop l else #()
    release  := λ l, l ← #false
    put      := λ q t, acquire (fst q); snd q ← injr (t, !(snd q)); release (fst q)
    take     := λ q, acquire (fst q);
                  match !(snd q) with
                  | injl _ => release (fst q); injl #()
                  | injr p => snd q ← snd p; release (fst q); injr (fst p)
    runTask  := λ q, match take q with injl _ => #() | injr t => (fst t) (snd t)
    worker   := rec loop q := runTask q; loop q
    init     := λ _, let q := (ref #false, ref (injl #())); fork (worker q); q

The setting of the library: the propositions `QProp I B GF` of the tower at any rank type `I`,
over any base `B` that has a heap, with any ghost state `GF`; the configurations `Cfg` of the
weakest precondition, and the interfaces `QIface`. -/

noncomputable section

namespace NoStepIndex
namespace QueueLibrary.Code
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

/-- The propositions: the tower at the rank type `I`, in any universe, over the base `B`, with the
ghost state `GF`. -/
abbrev QProp (I : Type u) [Rank I] (B : Type) [UCMRA B] (GF : Type u → Type u)
    [∀ X, UCMRA (GF X)] : Type u := IProp I B GF

/-- A configuration of the weakest precondition: a mask, an expression, a postcondition. -/
abbrev Cfg (I : Type u) [Rank I] (B : Type) [UCMRA B] (GF : Type u → Type u)
    [∀ X, UCMRA (GF X)] : Type u :=
  NSet (IName I) × Exp × (Val → QProp I B GF)

/-- An interface of the programs of the queue, a call specification: the operations of the
components that a client uses without implementing them. -/
abbrev QIface (I : Type u) [Rank I] (B : Type) [UCMRA B] (GF : Type u → Type u)
    [∀ X, UCMRA (GF X)] : Type u :=
  CallSpec (QProp I B GF) (IName I) Exp Val

end QueueLibrary.Code
end NoStepIndex

end
