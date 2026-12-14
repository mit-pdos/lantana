import NoStepIndex.HeapLang.Tactics

/-! # The public contracts of a queue and of its jobs

What a client sees of a task queue and of the jobs that it schedules. Every contract is an
ordinary specification: a weakest precondition, or an entailment between propositions, over an
abstract weakest precondition `W`, an abstract queue handle `H` and an abstract task predicate
`T`, all chosen by the implementation. Nothing here names a model, a rank, an invariant or a
knowledge: the module imports only the tactics of HeapLang, which reach neither foundation. A
module of this directory that reaches no other module of the package (a client, the body of a
callback, a provider) uses neither foundation either, and rule R6 of `scripts/check-layers.py`
checks it.

A contract is a structure of `Prop`. A module that needs one takes it as a hypothesis, so the
hypotheses of a theorem are what the module requires of the others, and a link is the
application of the theorem to the proofs that an implementation gives.

**The queue.** `□ H q` says that `q` is a queue; `T f a` admits one execution of `f a`.

| Contract | Statement |
|---|---|
| `Start W H init` | `init #()` returns a queue `q`, with `□ H q` |
| `Send W H T put` | `□ H q ∗ T f a ∗ Φ #() ⊢ W (put q (f, a)) Φ`: the task goes into the queue |
| `Poll W H run` | `□ H q ⊢ W (run q) True`: the worker runs the tasks of the queue |
| `Call W T` | `T f a ⊢ W (f a) True`: a task is safe to run |

**The jobs.** Three callbacks, each the code of its own provider: `twice run` runs a queue
twice, `repeatInc put` increments a private counter and puts itself back into the queue, and
`through` loads a function from a private cell and calls it. Their contracts make tasks; the
facade `Jobs` schedules two of them by ordinary weakest preconditions, with no task predicate.

| Contract | Statement |
|---|---|
| `Pump H T run` | `□ H q ⊢ T (twice run) q` |
| `Counter H T put` | `□ H q ∗ (∃ n, x ↦ #n) ⊢ T (repeatInc put) (q, x)` |
| `Adapter T` | `x ↦ f ∗ T f a ⊢ T through (x, a)` |
| `Jobs W H put run` | the facade: `scheduleCounter` and `schedulePump` |

The facade asks of a client only the queue handle and the private cell: `□ H q ∗ y ↦ #0` puts
the counter of `y` into `q`, and `□ H q ∗ x ↦ twice run` puts the pump of `q`, behind the
adapter of `x`.

**The program logic of a callback.** `plainWp S d J` is the plain weakest precondition of the
package (`pwp` at the mask `S`) over a registry, a domain `S`, a decoder `d` and an interface `J`.
The body of a callback is proved against the contracts at `plainWp S d J` for all of them
(`NoStepIndex/Examples/ProgramLogic/Modules/Registration.lean`): it never sees the knowledge that
the queue uses to admit it. -/

noncomputable section

namespace NoStepIndex
namespace Modules
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

/-- An abstract weakest precondition: an expression and a postcondition give a proposition. -/
abbrev Wp (PROP : Type _) := Exp → (Val → PROP) → PROP
/-- An abstract queue handle: `H q` says that `q` is a queue. -/
abbrev Handle (PROP : Type _) := Val → PROP
/-- An abstract task predicate: `T f a` admits one execution of `f a`. -/
abbrev Task (PROP : Type _) := Val → Val → PROP

section Queue

variable {PROP : Type _} [BI PROP]

/-- Creating a queue: `init #()` returns a queue. -/
structure Start (W : Wp PROP) (H : Handle PROP) (init : Val) : Prop where
  /-- `init #()` returns a value `q` with `□ H q`. -/
  start (Φ : Val → PROP) : (∀ q : Val, □ H q -∗ Φ q) ⊢ W hl(v(&init) #()) Φ

/-- Putting a task into a queue. -/
structure Send (W : Wp PROP) (H : Handle PROP) (T : Task PROP) (put : Val) : Prop where
  /-- `put q (f, a)` takes the task `T f a` and returns `#()`. -/
  send (q f a : Val) (Φ : Val → PROP) : iprop(□ H q ∗ T f a ∗ Φ hl_val(#())) ⊢
    W hl(v(&put) v(&q) v((&f,&a))) Φ

/-- Running the tasks of a queue. -/
structure Poll (W : Wp PROP) (H : Handle PROP) (run : Val) : Prop where
  /-- `run q` is safe on a queue. -/
  poll (q : Val) : □ H q ⊢ W hl(v(&run) v(&q)) (fun _ => iprop(True))

/-- Running a task. -/
structure Call (W : Wp PROP) (T : Task PROP) : Prop where
  /-- `f a` is safe on the task `T f a`. -/
  call (f a : Val) : T f a ⊢ W hl(v(&f) v(&a)) (fun _ => iprop(True))

end Queue

/-! ## The jobs -/

/-- The callback of the pump: it runs the queue `q`, its argument, twice. -/
def twice (run : Val) : Val := hl_val(λ q, v(&run) q; v(&run) q)

/-- The callback of the counter: on `(q, x)` it increments `x` and puts itself back into `q`,
with the same argument. -/
def repeatInc (put : Val) : Val :=
  hl_val(rec f p := snd(p) ← !snd(p) + #1; v(&put) (fst(p)) (f,p))

/-- The adapter: on `(x, a)` it loads a function from `x` and calls it on `a`. It knows no
queue and no function. -/
def through : Val := hl_val(λ p, (!fst(p)) (snd(p)))

/-- The argument of the counter: the queue `q` and the cell `x` of the counter. -/
abbrev pair (q : Val) (x : Loc) : Val := hl_val((&q,#x))

/-- The argument of the adapter: the cell `x` of the function, and the argument `a`. -/
abbrev indirect (x : Loc) (a : Val) : Val := hl_val((#x,&a))

section Jobs

variable {PROP : Type _} [BI PROP]

/-- The contract of the pump: on a queue, `twice run` is a task. -/
structure Pump (H : Handle PROP) (T : Task PROP) (run : Val) : Prop where
  /-- From `□ H q`, `twice run` on `q` is a task. -/
  ready (q : Val) : □ H q ⊢ T (twice run) q

variable [BIUpdate PROP] [HeapG PROP Loc (Option Val)]

/-- The contract of the counter: on a queue and a cell holding an integer, `repeatInc put` is a
task. -/
structure Counter (H : Handle PROP) (T : Task PROP) (put : Val) : Prop where
  /-- From `□ H q` and the cell `x` holding an integer, `repeatInc put` on `(q, x)` is a
  task. -/
  ready (q : Val) (x : Loc) :
    iprop(□ H q ∗ ∃ n : Int, x ↦ hl_val(#n)) ⊢ T (repeatInc put) (pair q x)

/-- The contract of the adapter: a cell holding a task's function makes `through` a task. -/
structure Adapter (T : Task PROP) : Prop where
  /-- From `x ↦ f` and the task `T f a`, `through` on `(x, a)` is a task. -/
  wrap (x : Loc) (f a : Val) : x ↦ f ∗ T f a ⊢ T through (indirect x a)

/-- **The facade of the jobs**, for a client that writes no callback of its own: it owns the
private cells and names the jobs that it wants. No task predicate occurs. -/
structure Jobs (W : Wp PROP) (H : Handle PROP) (put run : Val) : Prop where
  /-- Put the counter of the cell `y`, which holds `#0`, into the queue `q`. -/
  scheduleCounter (q : Val) (y : Loc) (Φ : Val → PROP) :
    iprop(□ H q ∗ y ↦ hl_val(#0) ∗ Φ hl_val(#())) ⊢
      W hl(v(&put) v(&q) v((&(repeatInc put), &(pair q y)))) Φ
  /-- Put the pump of `q`, behind the adapter of the cell `x`, into the queue `q`. -/
  schedulePump (q : Val) (x : Loc) (Φ : Val → PROP) :
    iprop(□ H q ∗ x ↦ twice run ∗ Φ hl_val(#())) ⊢
      W hl(v(&put) v(&q) v((&through, &(indirect x q)))) Φ

end Jobs

/-- The plain weakest precondition of the package over a registry, the domain `S`, at the
decoder `d`, against the interface `J`, at the mask `S`: the program logic at which the body of
a callback is proved, for every registry, domain, decoder and interface. -/
abbrev plainWp {PROP : Type _} [BI PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
    {Nm K : Type _} [Registry PROP Nm K] (S : NSet Nm) (d : K → PROP)
    (J : Iface PROP Nm Exp Val) : Wp PROP :=
  fun e Φ => pwp S d J ⊥ S e Φ

end Modules
end NoStepIndex
