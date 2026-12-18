module

public import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # Registering callbacks

The rule by which the author of a callback makes it a task (`docs/two-foundations.md` §5): an
implementation of the queue gives it as a contract, and the author of a provider uses it with the
proof of the body (`Examples/ProgramLogic/Modules/Providers.lean`). The body is proved under every
bound, at every decoder and against every call specification of the tower at which the contracts
of the queue hold, so it never sees the knowledge by which the queue admits it; a queue by
knowledge proves the rule by the coinduction of what is known (`Modules.Queue.groupRegistration`).
A client that only schedules named jobs needs neither
(`Examples/ProgramLogic/Modules/MailboxLimit.lean`).

The limit (`docs/two-foundations.md` §5, "The limits"): the proof of a registered body is uniform
in the bound and the decoder, so it has no rule to open an invariant that it names. It may still
run a task that opens one and was admitted directly, as `exchange` is in
`Examples/ProgramLogic/Modules/QueueLink.lean` (`scheduleExchange`). -/

@[expose] public section

namespace NoStepIndex
open Iris
open Iris.ProgramLogic Language.Notation
open Iris.HeapLang (Loc Exp Val)
open Modules.Contracts

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  [HeapG (IProp I B GF) Loc (Option Val)]

/-- The registration of a callback: a callback `f` on `a` that steps purely to `e` is a task from
`P` when `e` is safe from `P` under every bound, at every decoder and against every call
specification at which the queue's operations hold, the tasks embed (`T f' a' ⊢ T' f' a'`), and
`P` admits the callback again (`P ⊢ T' f a`). The step is the guard: the body may assume its own
admission because the call has taken a step. Both entailments consume their antecedent: nothing
duplicates a resource. -/
structure Modules.Registration (H : Handle (IProp I B GF)) (T : TaskPred (IProp I B GF))
    (put run : Val) : Prop where
  /-- The rule: the step `hstep`, and the body under every bound, at every decoder and call
  specification, give `P ⊢ T f a`. -/
  register (P : IProp I B GF) (f a : Val) (e : Exp) (hstep : hl(v(&f) v(&a)) -ᵖ-> e)
    (hbody : ∀ (β : Bound I) (d : Label I B GF U → IProp I B GF)
      (J : CallSpec (IProp I B GF) Exp Val) (T' : TaskPred (IProp I B GF)),
      Send (plain β d J) H T' put → Poll (plain β d J) H run →
      Call (plain β d J) T' → (∀ f' a', T f' a' ⊢ T' f' a') →
      (P ⊢ T' f a) → P ⊢ plain β d J e (fun _ => iprop(True))) :
    P ⊢ T f a

namespace Modules.Registration

/-- The registration of an indexed family of callbacks, at once, under the bounds, decoders and
call specifications of `Registration`: the body of each member may assume that every member is
admitted. The index may carry state of the proof alone; it need be neither finite nor recoverable
from the function and the argument. -/
structure GroupRegistration (H : Handle (IProp I B GF)) (T : TaskPred (IProp I B GF))
    (put run : Val) : Prop where
  /-- The rule: the steps `hstep`, and the bodies under every bound, at every decoder and call
  specification, give `P i ⊢ T (f i) (a i)` for every `i`. -/
  register (α : Type) (P : α → IProp I B GF) (f a : α → Val) (e : α → Exp)
    (hstep : ∀ i, hl(v(&(f i)) v(&(a i))) -ᵖ-> e i)
    (hbody : ∀ (β : Bound I) (d : Label I B GF U → IProp I B GF)
      (J : CallSpec (IProp I B GF) Exp Val) (T' : TaskPred (IProp I B GF)),
      Send (plain β d J) H T' put → Poll (plain β d J) H run →
      Call (plain β d J) T' → (∀ f' a', T f' a' ⊢ T' f' a') →
      (∀ i, P i ⊢ T' (f i) (a i)) → ∀ i, P i ⊢ plain β d J (e i) (fun _ => iprop(True)))
    (i : α) : P i ⊢ T (f i) (a i)

variable {H : Handle (IProp I B GF)} {T : TaskPred (IProp I B GF)} {put run : Val}

/-- The single rule is a family of one member. -/
theorem GroupRegistration.registration (r : GroupRegistration H T put run) :
    Registration H T put run where
  register P f a e hstep hbody :=
    r.register Unit (fun _ => P) (fun _ => f) (fun _ => a) (fun _ => e) (fun _ => hstep)
      (fun β d J T' send poll call embed self _ =>
        hbody β d J T' send poll call embed (self ()))
      ()

end Modules.Registration
end NoStepIndex

end
