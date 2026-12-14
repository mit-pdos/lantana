import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # The body of the counter

The proof of the callback `repeatInc put` of the counter, by the author of the counter. It sees only
the contract `Send` (`NoStepIndex/Examples/ProgramLogic/Modules/Contracts.lean`), at the plain
weakest precondition of any registry, domain, decoder and interface, with any task predicate `T`,
and a permission to put the counter back (`repost`): the instance of the program logic that
registration gives (`NoStepIndex/Examples/ProgramLogic/Modules/Registration.lean`). It never sees
the knowledge by which the queue admits the callback.

| Statement | Here |
|---|---|
| `repeatInc put` on `(q, y)` steps purely to its body | `repeatInc_beta` |
| the body increments `y` and puts the counter back, from its capture | `repeatIncBody_wp` |

The permission `repost` turns the capture, restored with the new integer, into the task of the
counter again. It consumes the capture: the counter is put back once. Nothing here says that a
task in the queue runs. -/

noncomputable section

namespace NoStepIndex
namespace Modules
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

/-- The body of `repeatInc put` on `(q, y)`: increment `y`, and put the counter back into `q`
with the same argument. -/
def repeatIncBody (put q : Val) (y : Loc) : Exp :=
  hl(snd(v(&(pair q y))) ← !snd(v(&(pair q y))) + #1;
     v(&put) (fst(v(&(pair q y)))) (v(&(repeatInc put)), v(&(pair q y))))

/-- `repeatInc put` on `(q, y)` steps purely to its body. -/
theorem repeatInc_beta (put q : Val) (y : Loc) :
    hl(v(&(repeatInc put)) v(&(pair q y))) -ᵖ-> repeatIncBody put q y :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {Nm K : Type _} [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP}
  {J : Iface PROP Nm Exp Val} {H : Handle PROP} {T : Task PROP} {put : Val}

/-- What the counter of `(q, y)` owns: the queue handle, and the cell `y` holding an integer. -/
abbrev counterCapture (H : Handle PROP) (q : Val) (y : Loc) : PROP :=
  iprop(□ H q ∗ ∃ n : Int, y ↦ hl_val(#n))

/-- **The body of the counter is safe** from its capture: load, increment, store, and put the
task that `repost` makes from the restored capture. -/
theorem repeatIncBody_wp (send : Send (plainWp S d J) H T put) (q : Val) (y : Loc)
    (repost : counterCapture H q y ⊢ T (repeatInc put) (pair q y)) :
    counterCapture H q y ⊢ plainWp S d J (repeatIncBody put q y) (fun _ => iprop(True)) := by
  unfold plainWp repeatIncBody
  iintro ⟨#Hq,%n,Hy⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hy
  iintro Hy
  hl_pures
  hl_bind
  iapply gwp_store $$ Hy
  iintro Hy
  hl_pures
  iapply send.send q (repeatInc put) (pair q y)
  isplitl []
  · iexact Hq
  isplitl [Hy]
  · iapply repost
    isplitl []
    · iexact Hq
    iexists n+1
    iexact Hy
  · itrivial

end Modules
end NoStepIndex
