module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # The interface of a task queue

A task queue: `put q (f, a)` puts the task of the call `f a` into the queue `q`, and `take q` takes
one out, if there is one; the handle `isQueue q` is persistent and has a code. A task is a stored
program, the pair `(f, a)` with the known claim that `f a` runs (`TaskQueue.task`, the claim of
Iris's `WP f a {{ _, True }}`). It is put and taken with its claim at the knowledge `G` of the
weakest precondition, so that the proof of a claim puts and runs the claims of its own knowledge:
a task may own the handle of the queue and put tasks, itself among them.

## Main statements
`TaskQueue`, `TaskQueue.run_spec`, `TaskQueue.worker_spec`, `TaskQueue.start_spec` -/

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

/-- The claim of the task `(f, a)`: the call `f a` runs from the full mask, with the postcondition
`True`. -/
abbrev task (f a : Val) : S.Claim :=
  S.callClaim ⊤ hl(&f &a) fun _ => code(True)

/-- The code of a task value `t`, the element that a task queue stores: a pair with the claim of
its task. -/
abbrev taskCode (t : Val) : S.Code :=
  code(∃ f a : Val, ⌜t = hl_val((&f, &a))⌝ ∗ known(task f a))

end TaskQueue

open TaskQueue (task)

/-- A task queue at the signature `S`: its programs, its handle with its laws, and the
specifications. -/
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

theorem worker_spec (q : Val) : {{ Q.isQueue q }} hl(&Q.worker &q) {{ v, RET v; False }} := by
  wp_start
  iintro %Φ #Hq -
  wp_cofix as IH
  wp_rec
  wp_apply run_spec $$ Hq with %v -
  wp_pures
  iapply IH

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
