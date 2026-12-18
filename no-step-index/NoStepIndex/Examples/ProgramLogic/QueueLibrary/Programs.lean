module

public import NoStepIndex.HeapLang.HeapLang

/-! # The programs of the task queue

The programs of the task queue under `Examples/ProgramLogic/Modules/Queue.lean` and of its spin
lock; the queue is `q = (lock, cell)`, and the cell holds a functional list, LIFO:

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
-/

@[expose] public noncomputable section

namespace NoStepIndex
namespace QueueLibrary.Programs
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation

/-- The spin lock's acquire: exchange `#true` in until `#false` comes out. -/
def acquire : Val := hl_val(rec loop l := if xchg(l, #true) then loop l else #())

/-- The spin lock's release. -/
def release : Val := hl_val(λ l, l ← #false)

/-- Put the task `t` into the queue `q = (lock, cell)`: push it on the list in the cell. -/
def put : Val :=
  hl_val(λ q t, v(&acquire) (fst(q)); snd(q) ← injr((t, !snd(q))); v(&release) (fst(q)))

/-- Take a task out of the queue: `injl #()` if it is empty, `injr t` for its first task `t`. -/
def take : Val :=
  hl_val(λ q, v(&acquire) (fst(q));
    match !snd(q) with
    | injl(_) => v(&release) (fst(q)); injl(#())
    | injr(p) => snd(q) ← snd(p); v(&release) (fst(q)); injr(fst(p)))

/-- Run one task of the queue, if there is one: a task `t = (f, a)` is run as `f a`. -/
def runTask : Val :=
  hl_val(λ q, match v(&take) q with
    | injl(_) => #()
    | injr(t) => (fst(t)) (snd(t)))

/-- The worker: run the tasks of the queue, for ever. -/
def worker : Val := hl_val(rec loop q := v(&runTask) q; loop q)

/-- Create a queue (an unlocked lock and an empty list) and fork a worker on it. -/
def init : Val :=
  hl_val(λ _, let q := (ref(#false), ref(injl(#()))); fork(v(&worker) q); q)

/-- The value of a list of tasks: `injl #()` for the empty list, `injr (t, ts)` for `t :: ts`. -/
def listVal : List Val → Val
  | [] => hl_val(injl(#()))
  | t :: ts => hl_val(injr((&t, &(listVal ts))))

theorem listVal_nil : listVal [] = hl_val(injl(#())) := rfl

theorem listVal_cons (t : Val) (ts : List Val) :
    listVal (t :: ts) = hl_val(injr((&t, &(listVal ts)))) := rfl

end QueueLibrary.Programs
end NoStepIndex

end
