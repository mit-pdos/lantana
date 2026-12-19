module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # The interface of a task queue

A task queue at a signature `S`, in the manner of the interface of a lock
(`HeapLang/Lib/Lock.lean`): three programs, `newQueue` makes a queue, `put q (f, a)` puts the task
of the function `f` at the argument `a` into the queue `q`, and `take q` takes a task out of it,
if there is one; the handle `isQueue q` (the value `q` is a queue), persistent, with a code
(`isQueue_hasCode`), so that a code stores it; and the
specifications of the programs as triples. A client is written against the interface,
`[Q : TaskQueue S]`, and closed at an instance: the queue on a lock
(`LockedQueue.instTaskQueue`) and the mailbox (`Mailbox.instTaskQueue`).

A task is a stored program: the pair `(f, a)` with the known claim that the call `f a` runs
(`TaskQueue.task f a`, the claim of Iris's `WP f a {{ _, True }}`). What a task owns is the
resource from which its claim is known; the handle of the queue that the task is put into may be
part of it, so that a task may put tasks, itself among them (by `Sig.known_cofix_pure_step`). A
task is put and taken with its claim at the knowledge `G` of the weakest precondition,
`known[G](task f a)`, so that the proof of a claim, at a generated knowledge, puts and runs the
claims of that knowledge: the specifications of `put` and `take` name `G`. A queue stores a task
as the code of a task value (`TaskQueue.taskCode`), which means at `G` the pair with the claim of
`G`.

Running one task, `Q.run q`, running the tasks of a queue for ever, `Q.worker q`, and making a
queue with its worker in a thread of its own, `Q.start #()`, are programs over the interface,
proved once (`TaskQueue.run_spec`, by `Sig.known_wp`; `TaskQueue.worker_spec`, by `wp_cofix`;
`TaskQueue.start_spec`).

## Main statements
`TaskQueue`, `TaskQueue.task`, `TaskQueue.run_spec`, `TaskQueue.worker_spec`,
`TaskQueue.start_spec` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open Formula
open scoped Sig

namespace TaskQueue

variable {S : Sig}

/-- The claim of the task of the function `f` at the argument `a`: the call `f a` runs from the
full mask, with the postcondition `True`. -/
abbrev task (f a : Val) : S.Claim :=
  S.callClaim ⊤ hl(&f &a) fun _ => code(True)

/-- The code of a task value `t`: a pair of a function and its argument, with the claim of the
task. The element that a task queue stores. -/
abbrev taskCode (t : Val) : S.Code :=
  code(∃ f a : Val, ⌜t = hl_val((&f, &a))⌝ ∗ known(task f a))

end TaskQueue

open TaskQueue (task)

/-- A task queue at the signature `S`: its programs, its handle, the handle's law and the
specifications of the programs. -/
class TaskQueue (S : Sig) where
  /-- Make an empty queue. -/
  newQueue : Val
  /-- Put a task into a queue. -/
  put : Val
  /-- Take a task out of a queue: `injl #()` if there is none, `injr t` for a task `t`. -/
  take : Val
  /-- The value `q` is a queue. -/
  isQueue (q : Val) : S.iProp
  /-- The handle is persistent. -/
  isQueue_persistent (q : Val) : Persistent (isQueue q)
  /-- The handle has a code: a code stores it under its name. -/
  isQueue_hasCode (q : Val) : HasCode S.level (isQueue q)
  /-- Making a queue gives its handle. -/
  newQueue_spec : {{ True }} hl(&newQueue #()) {{ q, RET q; isQueue q }}
  /-- Putting a task takes its claim. -/
  put_spec {G : S.Know} (q f a : Val) :
    {{ isQueue q ∗ known[G](task f a) }} hl(&put &q v((&f, &a))) @ G ; ⊤
    {{ RET hl_val(#()); True }}
  /-- Taking a task gives none, or a task with its claim. -/
  take_spec {G : S.Know} (q : Val) :
    {{ isQueue q }} hl(&take &q) @ G ; ⊤
    {{ v, RET v; ⌜v = hl_val(injl(#()))⌝ ∨
      ∃ f a : Val, ⌜v = hl_val(injr((&f, &a)))⌝ ∗ known[G](task f a) }}

attribute [instance_reducible] TaskQueue.isQueue_hasCode
attribute [instance] TaskQueue.isQueue_persistent TaskQueue.isQueue_hasCode

namespace TaskQueue

variable {S : Sig}

/-- Run one task of a queue, if there is one: a task `(f, a)` is run as `f a`. -/
def run (Q : TaskQueue S) : Val :=
  hl_val(λ q, match &Q.take q with
    | injl(_) => #()
    | injr(t) => (fst(t)) (snd(t)))

/-- Run the tasks of a queue, for ever. -/
def worker (Q : TaskQueue S) : Val :=
  hl_val(rec worker q := &Q.run q; worker q)

/-- Make a queue and fork its worker. -/
def start (Q : TaskQueue S) : Val :=
  hl_val(λ _, let q := &Q.newQueue #(); fork(&Q.worker q); q)

variable [Q : TaskQueue S]

/-- Running one task is safe: the task taken runs by its claim. -/
theorem run_spec (q : Val) : {{ Q.isQueue q }} hl(&Q.run &q) {{ v, RET v; True }} := by
  wp_start
  iintro %Φ #Hq HΦ
  wp_rec
  wp_apply Q.take_spec $$ Hq with %v (%hv | ⟨%f, %a, %hv, Ht⟩) <;> subst hv
  · wp_pures
    iapply HΦ
    itrivial
  · wp_smart_apply Sig.known_wp $$ Ht with %v -
    iapply HΦ
    itrivial

/-- The worker is safe: it runs the tasks of the queue for ever, by the coinduction of the weakest
precondition. -/
theorem worker_spec (q : Val) : {{ Q.isQueue q }} hl(&Q.worker &q) {{ v, RET v; False }} := by
  wp_start
  iintro %Φ #Hq -
  wp_cofix as IH
  wp_rec
  wp_apply run_spec $$ Hq with %v -
  wp_pures
  iapply IH

/-- Starting a queue gives its handle; its worker runs in a thread of its own. -/
theorem start_spec : {{ True }} hl(&Q.start #()) {{ q, RET q; Q.isQueue q }} := by
  wp_start
  iintro %Φ - HΦ
  wp_rec
  wp_apply Q.newQueue_spec with %q #Hq
  wp_pures
  wp_fork
  · wp_apply worker_spec $$ Hq with %v -
    itrivial
  · wp_pures
    iapply HΦ $$ Hq

end TaskQueue

end HeapLang
end NoStepIndex

end
