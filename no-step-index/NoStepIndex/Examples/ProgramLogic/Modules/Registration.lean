import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # Registering callbacks

The rule by which the author of a callback makes it a task (`docs/two-foundations.md`, §5). An
implementation of the queue gives it, as a contract `Registration H T put run`; the author of a
provider uses it, with the proof of the body of the callback
(`Examples/ProgramLogic/Modules/Providers.lean`). A client that only schedules named jobs needs
neither: the application of `Examples/ProgramLogic/Modules/Application.lean` does not import this
module, and the second backend, the mailbox, gives its jobs and admits no registration
(`Examples/ProgramLogic/Modules/MailboxLimit.lean`).

**The rule.** Take a callback `f` on the argument `a` that takes one pure step to `e` (`beta`),
and a resource `D` that the author chooses: what admits the call. Then `D ⊢ T f a` when the body
`e` is safe from `D` at every instance of the program logic: every registry, domain `S`, decoder
`d` and interface `J`, and every task predicate `U`, such that

* the operations of the queue hold at `plainWp S d J` with the tasks `U` (`Send`, `Poll`, `Call`,
  `Examples/ProgramLogic/Modules/Contracts.lean`);
* the tasks already made are tasks there: `T g b ⊢ U g b`;
* `D` admits the callback again: `D ⊢ U f a`, so the body may put itself back into the queue once
  it has restored `D`.

Both entailments go one way and consume their antecedent: nothing duplicates a resource. The proof
of a body sees `S`, `d`, `J` and `U` as parameters, and the contracts at them; it never sees the
knowledge by which the queue admits the callback. A queue by knowledge proves the rule by the
coinduction of what is known (`Examples/ProgramLogic/Modules/QueueRegistration.lean`): `U` is the
claims of a global knowledge `G`, `plainWp S d J` the weakest precondition at the decoder of `G`
with the calls of `G`, the tasks embed because what is known is below every global knowledge, and
`D ⊢ U f a` is the hypothesis of coinduction.

**The indexed form.** `GroupRegistration` registers a family of callbacks `f i` on `a i`, for an
index `i` of any type, at once: the body of each member may assume that every member is admitted
(`∀ j, D j ⊢ U (f j) (a j)`), so callbacks that depend on each other are made tasks together. The
index may carry state of the proof alone; it need be neither finite nor recoverable from the code
and the argument. A family of one member is the single rule (`GroupRegistration.registration`).

**The limit** (`docs/two-foundations.md`, §5, "The limits"). The proof of a registered body is
uniform in the registry, the domain and the decoder, so it has no rule to open an invariant that
it names: at an arbitrary decoder the label means nothing in particular. It may still run a task
that opens one and was admitted directly: the callback `exchange` of
`Examples/ProgramLogic/Foundations/Callback.lean`, which opens the invariant of its cell, is
proved against the global knowledge of the queue as a known claim and put into the queue by
`Send` (`Examples/ProgramLogic/Modules/QueueLink.lean`, `scheduleExchange`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Modules.Contracts

universe u

variable {PROP : Type u} [BI PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]

/-- **The registration of a callback.** A callback `f` on `a` that steps purely to `e` is a task
from `D` when `e` is safe from `D` at every instance of the program logic at which the queue's
operations hold, the tasks embed, and `D` admits the callback again. -/
structure Modules.Registration (H : Handle PROP) (T : Contracts.Task PROP) (put run : Val) :
    Prop where
  /-- The rule: the step `beta`, and the body at every instance, give `D ⊢ T f a`. -/
  register (D : PROP) (f a : Val) (e : Exp) (beta : hl(v(&f) v(&a)) -ᵖ-> e)
    (body : ∀ {Nm K : Type u} [Registry PROP Nm K] (S : NSet Nm) (d : K → PROP)
      (J : CallSpec PROP Nm Exp Val) (U : Contracts.Task PROP),
      Send (plainWp S d J) H U put → Poll (plainWp S d J) H run →
      Call (plainWp S d J) U → (∀ g b, T g b ⊢ U g b) →
      (D ⊢ U f a) → D ⊢ plainWp S d J e (fun _ => iprop(True))) :
    D ⊢ T f a

namespace Modules.Registration

/-- **The registration of an indexed family of callbacks.** The callbacks `f i` on `a i`, which
step purely to `e i`, are tasks from `D i` when every body `e i` is safe from `D i` at every
instance at which the queue's operations hold, the tasks embed, and every `D j` admits the
callback `f j` on `a j`. -/
structure GroupRegistration (H : Handle PROP) (T : Contracts.Task PROP) (put run : Val) :
    Prop where
  /-- The rule: the steps `beta`, and the bodies at every instance, give `D i ⊢ T (f i) (a i)`
  for every `i`. -/
  register (I : Type) (D : I → PROP) (f a : I → Val) (e : I → Exp)
    (beta : ∀ i, hl(v(&(f i)) v(&(a i))) -ᵖ-> e i)
    (body : ∀ {Nm K : Type u} [Registry PROP Nm K] (S : NSet Nm) (d : K → PROP)
      (J : CallSpec PROP Nm Exp Val) (U : Contracts.Task PROP),
      Send (plainWp S d J) H U put → Poll (plainWp S d J) H run →
      Call (plainWp S d J) U → (∀ g b, T g b ⊢ U g b) →
      (∀ i, D i ⊢ U (f i) (a i)) → ∀ i, D i ⊢ plainWp S d J (e i) (fun _ => iprop(True)))
    (i : I) : D i ⊢ T (f i) (a i)

variable {H : Handle PROP} {T : Contracts.Task PROP} {put run : Val}

/-- **The single rule is a family of one member.** -/
theorem GroupRegistration.registration (r : GroupRegistration H T put run) :
    Registration H T put run where
  register D f a e beta body :=
    r.register Unit (fun _ => D) (fun _ => f) (fun _ => a) (fun _ => e) (fun _ => beta)
      (fun S d J U send poll call embed self _ =>
        body S d J U send poll call embed (self ()))
      ()

end Modules.Registration
end NoStepIndex
