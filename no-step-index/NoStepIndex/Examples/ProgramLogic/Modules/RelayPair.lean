import NoStepIndex.Examples.ProgramLogic.Modules.Relay
import NoStepIndex.Examples.ProgramLogic.Modules.Registration

/-! # The relay pair, registered together

The two callbacks of `NoStepIndex/Examples/ProgramLogic/Modules/Relay.lean`, each proved assuming
that the other is a task, made tasks at once by the indexed registration rule
(`NoStepIndex/Examples/ProgramLogic/Modules/Registration.lean`), with the index `Bool` (`true` the
left callback, `false` the right one) and one resource for both, `owns H q x`. The body of each
index is the theorem of `NoStepIndex/Examples/ProgramLogic/Modules/Relay.lean`, applied to the
hypothesis that the other index is admitted. Then the task interface is hidden again: the contract
`Schedule` launches the pair by an ordinary weakest precondition, with no task predicate.

| Statement | Here |
|---|---|
| both callbacks of the packet are tasks, from `owns H q x` | `ready` |
| launch the pair: put the left callback with the packet | `Schedule` |
| the indexed rule and `Send` give `Schedule` | `schedule` |

The author of the pair sees the contracts, the rule and the two bodies; no representation of the
queue, no knowledge. -/

noncomputable section

namespace NoStepIndex
namespace Modules.Relay
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

/-- The packet of the pair on the queue `q` and the cell `x`. -/
abbrev arg (put run q : Val) (x : Loc) : Val := packet q (left put run) (right put) x

/-- The callback of an index: `true` the left one, `false` the right one. -/
def side (put run : Val) (i : Bool) : Val := if i then left put run else right put

/-- The body of the callback of an index, on `a`. -/
def rest (put run a : Val) (i : Bool) : Exp :=
  if i then leftBody put run a else rightBody put a

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {H : Handle PROP} {T : Task PROP} {put run : Val} {W : Wp PROP}

/-- **Both callbacks are tasks**, from what the packet owns: one use of the indexed rule, whose
body at each index is the body of that callback, with the other index as its partner. -/
theorem ready (r : GroupRegistration H T put run) (q : Val) (x : Loc) (i : Bool) :
    owns H q x ⊢ T (side put run i) (arg put run q x) := by
  refine r.register Bool (fun _ => owns H q x) (side put run)
    (fun _ => arg put run q x) (rest put run (arg put run q x)) ?_ ?_ i
  · intro b
    cases b
    · exact right_beta _ _
    · exact left_beta _ _ _
  · intro Nm K reg S d J U send poll call embed peer b
    cases b
    · exact rightBody_wp send q (left put run) (right put) x (peer true)
    · exact leftBody_wp send poll q (left put run) (right put) x (peer false)

/-- Launching the pair: from what the packet owns, put the left callback with the packet. -/
structure Schedule (W : Wp PROP) (H : Handle PROP) (put run : Val) : Prop where
  /-- Put `left put run` with the packet of `q` and `x` into the queue `q`. -/
  launch (q : Val) (x : Loc) (Φ : Val → PROP) :
    owns H q x ∗ Φ hl_val(#()) ⊢
      W hl(v(&put) v(&q) v((&(left put run), &(arg put run q x)))) Φ

/-- **Launching the pair**, from the indexed rule and `Send`: the left callback is a task. -/
theorem schedule (r : GroupRegistration H T put run) (send : Send W H T put) :
    Schedule W H put run where
  launch q x Φ := by
    iintro ⟨⟨#Hq,Hx⟩,HΦ⟩
    iapply send.send q (left put run) (arg put run q x)
    isplitl []
    · iexact Hq
    isplitl [Hx]
    · have task : owns H q x ⊢ T (left put run) (arg put run q x) :=
        ready r q x true
      iapply task
      isplitl []
      · iexact Hq
      iexact Hx
    · iexact HΦ

end Modules.Relay
end NoStepIndex
