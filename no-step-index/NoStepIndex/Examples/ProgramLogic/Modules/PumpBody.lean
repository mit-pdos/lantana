import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # The body of the pump

The proof of the callback `twice run` of the pump, by the author of the pump. It sees only the
contract `Poll` (`NoStepIndex/Examples/ProgramLogic/Modules/Contracts.lean`), at the plain weakest
precondition of any registry, domain, decoder and interface: the instance of the program logic that
registration gives (`NoStepIndex/Examples/ProgramLogic/Modules/Registration.lean`). It never sees
the task predicate, nor the knowledge by which the queue admits the callback.

| Statement | Here |
|---|---|
| `twice run` on `q` steps purely to its body | `twice_beta` |
| the body runs the queue twice, from `□ H q` | `twiceBody_wp` |

The first run is not in tail position: it is followed by the second, by an ordinary
continuation. -/

noncomputable section

namespace NoStepIndex
namespace Modules
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

/-- The body of `twice run` on `q`: run the queue `q` twice. -/
def twiceBody (run q : Val) : Exp :=
  hl(v(&run) v(&q); v(&run) v(&q))

/-- `twice run` on `q` steps purely to its body. -/
theorem twice_beta (run q : Val) :
    hl(v(&(twice run)) v(&q)) -ᵖ-> twiceBody run q :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {Nm K : Type _} [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP}
  {J : Iface PROP Nm Exp Val} {H : Handle PROP} {run : Val}

/-- **The body of the pump is safe** from a queue handle, by `Poll` twice. -/
theorem twiceBody_wp (poll : Poll (plainWp S d J) H run) (q : Val) :
    □ H q ⊢ plainWp S d J (twiceBody run q) (fun _ => iprop(True)) := by
  unfold plainWp twiceBody
  iintro #Hq
  iapply pwp_seq
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply poll.poll q
    iexact Hq
  iintro %v -
  iapply poll.poll q
  iexact Hq

end Modules
end NoStepIndex
