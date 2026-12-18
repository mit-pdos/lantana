module

public import NoStepIndex.HeapLang.Tactics

/-! # The public contracts of a queue and of its jobs

What a client sees of a task queue and of the jobs that it schedules (`docs/two-foundations.md`
§5, "What a user gets"). Every contract is an ordinary specification over an abstract weakest
precondition `W`, an abstract queue handle `H` and an abstract task predicate `T`, all chosen by
the implementation: `□ H q` says that `q` is a queue, and `T f a` admits one run of `f a`.
Nothing here names a model, a rank, an invariant or a knowledge, and the modules built on these
contracts alone use neither foundation (rule R6 of `scripts/check-layers.py`). A contract is a
structure of `Prop`; a module that needs one takes it as a hypothesis, and a link applies the
theorem to the proofs that an implementation gives. The body of a callback is proved at
`plain S d J`, at the full mask, for every registry, domain, decoder and call specification.

The files of `Examples/ProgramLogic/Modules/` are read from this one, by role: the registration
rule (`Registration.lean`), the facade (`Facade.lean`), the client (`Application.lean`) and the
providers (`Providers.lean`); then the mailbox, a backend on ranks alone (`Mailbox.lean`,
`MailboxLink.lean`, `MailboxLimit.lean`); then the queue by knowledge (`Queue.lean`, on the library
`Examples/ProgramLogic/QueueLibrary/`), `QueueLink.lean` and `RegistrationPair.lean`. -/

@[expose] public section

namespace NoStepIndex
namespace Modules.Contracts
open Iris
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation

/-- An abstract weakest precondition: an expression and a postcondition give a proposition. -/
abbrev Wp (PROP : Type _) := Exp → (Val → PROP) → PROP
/-- An abstract queue handle: `H q` says that `q` is a queue. -/
abbrev Handle (PROP : Type _) := Val → PROP
/-- An abstract task predicate: `T f a` admits one run of `f a`. -/
abbrev TaskPred (PROP : Type _) := Val → Val → PROP

section Queue

variable {PROP : Type _} [BI PROP]

/-- Creating a queue: `init #()` returns a queue. -/
structure Start (W : Wp PROP) (H : Handle PROP) (init : Val) : Prop where
  /-- `init #()` returns a value `q` with `□ H q`. -/
  start (Φ : Val → PROP) : (∀ q : Val, □ H q -∗ Φ q) ⊢ W hl(v(&init) #()) Φ

/-- Putting a task into a queue. -/
structure Send (W : Wp PROP) (H : Handle PROP) (T : TaskPred PROP) (put : Val) : Prop where
  /-- `put q (f, a)` takes the task `T f a` and returns `#()`. -/
  send (q f a : Val) (Φ : Val → PROP) : iprop(□ H q ∗ T f a ∗ Φ hl_val(#())) ⊢
    W hl(v(&put) v(&q) v((&f,&a))) Φ

/-- Running the tasks of a queue. -/
structure Poll (W : Wp PROP) (H : Handle PROP) (run : Val) : Prop where
  /-- `run q` is safe on a queue. -/
  poll (q : Val) : □ H q ⊢ W hl(v(&run) v(&q)) (fun _ => iprop(True))

/-- Running a task. -/
structure Call (W : Wp PROP) (T : TaskPred PROP) : Prop where
  /-- `f a` is safe on the task `T f a`. -/
  call (f a : Val) : T f a ⊢ W hl(v(&f) v(&a)) (fun _ => iprop(True))

end Queue

/-! ## The jobs -/

/-- The callback of the pump: it runs the queue `q`, its argument, twice. -/
def twice (run : Val) : Val := hl_val(λ q, v(&run) q; v(&run) q)

/-- The callback of the counter: on `(q, l)` it increments the cell `l` and puts itself back into
`q`, with the same argument. -/
def repeatInc (put : Val) : Val :=
  hl_val(rec f p := snd(p) ← !snd(p) + #1; v(&put) (fst(p)) (f,p))

/-- The adapter: on `(l, a)` it loads a function from the cell `l` and calls it on `a`. It knows
no queue and no function. -/
def through : Val := hl_val(λ p, (!fst(p)) (snd(p)))

/-- The argument of the counter: the queue `q` and the cell `l` of the counter. -/
abbrev counterArg (q : Val) (l : Loc) : Val := hl_val((&q,#l))

/-- The argument of the adapter: the cell `l` of the function, and the argument `a`. -/
abbrev adapterArg (l : Loc) (a : Val) : Val := hl_val((#l,&a))

section Jobs

variable {PROP : Type _} [BI PROP]

/-- The contract of the pump: on a queue, `twice run` is a task. -/
structure Pump (H : Handle PROP) (T : TaskPred PROP) (run : Val) : Prop where
  /-- From `□ H q`, `twice run` on `q` is a task. -/
  ready (q : Val) : □ H q ⊢ T (twice run) q

variable [BIUpdate PROP] [HeapG PROP Loc (Option Val)]

/-- What the counter of `(q, l)` owns: the queue handle, and the cell `l` holding an integer. -/
abbrev counterCapture (H : Handle PROP) (q : Val) (l : Loc) : PROP :=
  iprop(□ H q ∗ ∃ n : Int, l ↦ hl_val(#n))

/-- The contract of the counter: on a queue and a cell holding an integer, `repeatInc put` is a
task. -/
structure Counter (H : Handle PROP) (T : TaskPred PROP) (put : Val) : Prop where
  /-- From `□ H q` and the cell `l` holding an integer, `repeatInc put` on `(q, l)` is a
  task. -/
  ready (q : Val) (l : Loc) : counterCapture H q l ⊢ T (repeatInc put) (counterArg q l)

/-- The contract of the adapter: a cell holding a task's function makes `through` a task. -/
structure Adapter (T : TaskPred PROP) : Prop where
  /-- From `l ↦ f` and the task `T f a`, `through` on `(l, a)` is a task. -/
  wrap (l : Loc) (f a : Val) : l ↦ f ∗ T f a ⊢ T through (adapterArg l a)

/-- The facade of the jobs, for a client that writes no callback of its own: it owns the private
cells and names the jobs that it wants. No task predicate occurs. -/
structure Jobs (W : Wp PROP) (H : Handle PROP) (put run : Val) : Prop where
  /-- Put the counter of the cell `l`, which holds `#0`, into the queue `q`. -/
  schedule_counter (q : Val) (l : Loc) (Φ : Val → PROP) :
    iprop(□ H q ∗ l ↦ hl_val(#0) ∗ Φ hl_val(#())) ⊢
      W hl(v(&put) v(&q) v((&(repeatInc put), &(counterArg q l)))) Φ
  /-- Put the pump of `q`, behind the adapter of the cell `l`, into the queue `q`. -/
  schedule_pump (q : Val) (l : Loc) (Φ : Val → PROP) :
    iprop(□ H q ∗ l ↦ twice run ∗ Φ hl_val(#())) ⊢
      W hl(v(&put) v(&q) v((&through, &(adapterArg l q)))) Φ

end Jobs

/-- The plain weakest precondition of the package over a registry, the domain `S`, at the
decoder `d`, against the call specification `J`, at the full mask `NSet.univ`: the program logic
at which the body of a callback is proved, for every registry, domain, decoder and call
specification. The mask is the full mask whatever the domain: an implementation opens its
invariants from it, and a contract names none of them. -/
abbrev plain {PROP : Type _} [BI PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
    {Ce Nm K : Type _} [Registry PROP Ce Nm K] (S : NSet Ce) (d : K → PROP)
    (J : CallSpec PROP Nm Exp Val) : Wp PROP :=
  fun e Φ => pwp S d J ⊥ NSet.univ e Φ

end Modules.Contracts
end NoStepIndex

end
