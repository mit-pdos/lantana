import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # The body of the adapter

The proof of the callback `through` of the adapter, by the author of the adapter. It sees only the
contract `Call` (`NoStepIndex/Examples/ProgramLogic/Modules/Contracts.lean`), at the plain weakest
precondition of any registry, domain, decoder and interface, with any task predicate `T`: the
instance of the program logic that registration gives
(`NoStepIndex/Examples/ProgramLogic/Modules/Registration.lean`). The adapter calls code that it does
not know, and knows no queue.

| Statement | Here |
|---|---|
| `through` on `(x, a)` steps purely to its body | `through_beta` |
| the body loads `f` from `x` and calls it on `a`, from `x ↦ f ∗ T f a` | `throughBody_wp` | -/

noncomputable section

namespace NoStepIndex
namespace Modules
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

/-- The body of `through` on `(x, a)`: load the function from `x` and call it on `a`. -/
def throughBody (x : Loc) (a : Val) : Exp :=
  hl((!fst(v(&(indirect x a)))) (snd(v(&(indirect x a)))))

/-- `through` on `(x, a)` steps purely to its body. -/
theorem through_beta (x : Loc) (a : Val) :
    hl(v(&through) v(&(indirect x a))) -ᵖ-> throughBody x a :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {Nm K : Type _} [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP}
  {J : Iface PROP Nm Exp Val} {T : Task PROP}

/-- **The body of the adapter is safe** from the cell of the function and its task: load the
function, and call it by `Call`. -/
theorem throughBody_wp (call : Call (plainWp S d J) T) (x : Loc) (f a : Val) :
    x ↦ f ∗ T f a ⊢ plainWp S d J (throughBody x a) (fun _ => iprop(True)) := by
  unfold plainWp throughBody
  iintro ⟨Hx, HT⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hx
  iintro -
  iapply call.call f a
  iexact HT

end Modules
end NoStepIndex
