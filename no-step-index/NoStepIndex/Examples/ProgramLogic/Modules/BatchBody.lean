import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # The body of a callback that is a client of the jobs

The proof of the callback `batch put run`, by its author: on a queue `q`, it allocates a counter and
the cell of a pump, and schedules both through the facade `Jobs`. It is a client of the jobs, like
the application of `NoStepIndex/Examples/ProgramLogic/Modules/Application.lean`, and it will itself
be registered (`NoStepIndex/Examples/ProgramLogic/Modules/BatchProvider.lean`). It sees only `Jobs`
(`NoStepIndex/Examples/ProgramLogic/Modules/Contracts.lean`), at the plain weakest precondition of
any registry, domain, decoder and interface: no task predicate occurs in its statements.

| Statement | Here |
|---|---|
| `batch put run` on `q` steps purely to its body | `batch_beta` |
| the body schedules a counter and a pump, from `□ H q` | `batchBody_wp` | -/

noncomputable section

namespace NoStepIndex
namespace Modules
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

/-- The callback that schedules a counter and a pump on the queue `q`, its argument. -/
def batch (put run : Val) : Val := hl_val(λ q,
  let y := ref(#0); let x := ref(v(&(twice run)));
  v(&put) q (v(&(repeatInc put)), (q, y));
  v(&put) q (v(&through), (x, q)))

/-- The body of `batch put run` on `q`: allocate the counter `y` and the cell `x` of the pump,
and schedule the counter and the pump behind the adapter. -/
def batchBody (put run q : Val) : Exp :=
  hl(let y := ref(#0); let x := ref(v(&(twice run)));
    v(&put) v(&q) (v(&(repeatInc put)), (v(&q), y));
    v(&put) v(&q) (v(&through), (x, v(&q))))

/-- `batch put run` on `q` steps purely to its body. -/
theorem batch_beta (put run q : Val) :
    hl(v(&(batch put run)) v(&q)) -ᵖ-> batchBody put run q :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {Nm K : Type _} [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP}
  {J : Iface PROP Nm Exp Val} {H : Handle PROP} {put run : Val}

/-- **The body of `batch` is safe** from a queue handle, by the two operations of `Jobs`. -/
theorem batchBody_wp (jobs : Jobs (plainWp S d J) H put run) (q : Val) :
    □ H q ⊢ plainWp S d J (batchBody put run q) (fun _ => iprop(True)) := by
  unfold plainWp batchBody
  iintro #Hq
  hl_bind
  iapply gwp_alloc
  iintro %y Hy
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %x Hx
  hl_pures
  iapply pwp_seq
  iapply jobs.scheduleCounter q y
  isplitl []
  · iexact Hq
  isplitl [Hy]
  · iexact Hy
  hl_pures
  iapply jobs.schedulePump q x
  isplitl []
  · iexact Hq
  isplitl [Hx]
  · iexact Hx
  itrivial

end Modules
end NoStepIndex
