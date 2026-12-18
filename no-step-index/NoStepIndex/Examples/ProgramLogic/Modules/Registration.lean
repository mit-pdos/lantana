module

public import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # Registering callbacks

The rule by which the author of a callback makes it a task (`docs/two-foundations.md` §5): an
implementation of the queue gives it as a contract, and the author of a provider uses it with the
proof of the body (`Examples/ProgramLogic/Modules/Providers.lean`). The body is proved at every
instance of the program logic at which the contracts of the queue hold, so it never sees the
knowledge by which the queue admits it; a queue by knowledge proves the rule by the coinduction of
what is known (`Modules.Queue.groupRegistration`). A client that only
schedules named jobs needs neither (`Examples/ProgramLogic/Modules/MailboxLimit.lean`).

The limit (`docs/two-foundations.md` §5, "The limits"): the proof of a registered body is uniform
in the registry, the domain and the decoder, so it has no rule to open an invariant that it names.
It may still run a task that opens one and was admitted directly, as `exchange` is in
`Examples/ProgramLogic/Modules/QueueLink.lean` (`scheduleExchange`). -/

@[expose] public section

namespace NoStepIndex
open Iris
open Iris.ProgramLogic Language.Notation
open Iris.HeapLang (Loc Exp Val)
open Modules.Contracts

universe u

variable {PROP : Type u} [BI PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]

/-- The registration of a callback: a callback `f` on `a` that steps purely to `e` is a task from
`P` when `e` is safe from `P` at every instance at which the queue's operations hold, the tasks
embed (`T f' a' ⊢ T' f' a'`), and `P` admits the callback again (`P ⊢ T' f a`). The step is the
guard: the body may assume its own admission because the call has taken a step. Both entailments
consume their antecedent: nothing duplicates a resource. The instances are the registries whose
cells and labels are in the universe of `PROP` and whose names are in `Type`, as the names of the
tower (`Nat`) are at every universe of ranks. -/
structure Modules.Registration (H : Handle PROP) (T : TaskPred PROP) (put run : Val) : Prop where
  /-- The rule: the step `hstep`, and the body at every instance, give `P ⊢ T f a`. -/
  register (P : PROP) (f a : Val) (e : Exp) (hstep : hl(v(&f) v(&a)) -ᵖ-> e)
    (hbody : ∀ {Ce : Type u} {Nm : Type} {K : Type u} [Registry PROP Ce Nm K] (S : NSet Ce)
      (d : K → PROP) (J : CallSpec PROP Nm Exp Val) (T' : TaskPred PROP),
      Send (plain S d J) H T' put → Poll (plain S d J) H run →
      Call (plain S d J) T' → (∀ f' a', T f' a' ⊢ T' f' a') →
      (P ⊢ T' f a) → P ⊢ plain S d J e (fun _ => iprop(True))) :
    P ⊢ T f a

namespace Modules.Registration

/-- The registration of an indexed family of callbacks, at once, at the instances of
`Registration`: the body of each member may assume that every member is admitted. The index may
carry state of the proof alone; it need be neither finite nor recoverable from the function and
the argument. -/
structure GroupRegistration (H : Handle PROP) (T : TaskPred PROP) (put run : Val) : Prop where
  /-- The rule: the steps `hstep`, and the bodies at every instance, give `P i ⊢ T (f i) (a i)`
  for every `i`. -/
  register (α : Type) (P : α → PROP) (f a : α → Val) (e : α → Exp)
    (hstep : ∀ i, hl(v(&(f i)) v(&(a i))) -ᵖ-> e i)
    (hbody : ∀ {Ce : Type u} {Nm : Type} {K : Type u} [Registry PROP Ce Nm K] (S : NSet Ce)
      (d : K → PROP) (J : CallSpec PROP Nm Exp Val) (T' : TaskPred PROP),
      Send (plain S d J) H T' put → Poll (plain S d J) H run →
      Call (plain S d J) T' → (∀ f' a', T f' a' ⊢ T' f' a') →
      (∀ i, P i ⊢ T' (f i) (a i)) → ∀ i, P i ⊢ plain S d J (e i) (fun _ => iprop(True)))
    (i : α) : P i ⊢ T (f i) (a i)

variable {H : Handle PROP} {T : TaskPred PROP} {put run : Val}

/-- The single rule is a family of one member. -/
theorem GroupRegistration.registration (r : GroupRegistration H T put run) :
    Registration H T put run where
  register P f a e hstep hbody :=
    r.register Unit (fun _ => P) (fun _ => f) (fun _ => a) (fun _ => e) (fun _ => hstep)
      (fun S d J T' send poll call embed self _ =>
        hbody S d J T' send poll call embed (self ()))
      ()

end Modules.Registration
end NoStepIndex

end
