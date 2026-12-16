module

public import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # Registering callbacks

The rule by which the author of a callback makes it a task (`docs/two-foundations.md` §5): an
implementation of the queue gives it as a contract, and the author of a provider uses it with the
proof of the body (`Examples/ProgramLogic/Modules/Providers.lean`). The body is proved at every
instance of the program logic at which the contracts of the queue hold, so it never sees the
knowledge by which the queue admits it; a queue by knowledge proves the rule by the coinduction of
what is known (`Examples/ProgramLogic/Modules/QueueRegistration.lean`). A client that only
schedules named jobs needs neither (`Examples/ProgramLogic/Modules/MailboxLimit.lean`).

The limit (`docs/two-foundations.md` §5, "The limits"): the proof of a registered body is uniform
in the registry, the domain and the decoder, so it has no rule to open an invariant that it names.
It may still run a task that opens one and was admitted directly, as `exchange` is in
`Examples/ProgramLogic/Modules/QueueLink.lean` (`scheduleExchange`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Modules.Contracts

universe u

variable {PROP : Type u} [BI PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]

/-- The registration of a callback: a callback `f` on `a` that steps purely to `e` is a task from
`D` when `e` is safe from `D` at every instance at which the queue's operations hold, the tasks
embed (`T g b ⊢ U g b`), and `D` admits the callback again (`D ⊢ U f a`). Both entailments
consume their antecedent: nothing duplicates a resource. -/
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

/-- The registration of an indexed family of callbacks, at once: the body of each member may
assume that every member is admitted. The index may carry state of the proof alone; it need be
neither finite nor recoverable from the code and the argument. -/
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

/-- The single rule is a family of one member. -/
theorem GroupRegistration.registration (r : GroupRegistration H T put run) :
    Registration H T put run where
  register D f a e beta body :=
    r.register Unit (fun _ => D) (fun _ => f) (fun _ => a) (fun _ => e) (fun _ => beta)
      (fun S d J U send poll call embed self _ =>
        body S d J U send poll call embed (self ()))
      ()

end Modules.Registration
end NoStepIndex

end
