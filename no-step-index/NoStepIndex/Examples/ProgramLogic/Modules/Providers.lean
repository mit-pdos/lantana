import NoStepIndex.Examples.ProgramLogic.Modules.Registration

/-! # Three providers by registration

The pump, the counter and the adapter of `Examples/ProgramLogic/Modules/Contracts.lean`, each made
a task by one use of the registration rule (`Examples/ProgramLogic/Modules/Registration.lean`)
from the proof of the body of its callback (`twiceBody_wp`, `repeatIncBody_wp`,
`throughBody_wp`). A body is proved from the contracts alone, at the plain weakest precondition of
any registry, domain, decoder and interface: its author sees neither the representation of the
queue nor the knowledge by which the queue admits callbacks (`docs/two-foundations.md`, §5). Each
provider uses one hypothesis of the rule:

| Contract | Resource `D` | The body uses | Here |
|---|---|---|---|
| `Pump` | `□ H q` | `Poll` | `registerPump` |
| `Counter` | `□ H q ∗ ∃ n, x ↦ #n` | `Send`; `D` admits the counter again | `registerCounter` |
| `Adapter` | `x ↦ f ∗ T f a` | `Call`; the task `T f a` embeds | `registerAdapter` | -/

noncomputable section

namespace NoStepIndex
namespace Modules.Providers
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Modules.Contracts

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {Nm K : Type _} [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP}
  {J : CallSpec PROP Nm Exp Val} {H : Handle PROP} {T : Contracts.Task PROP} {put run : Val}

/-! ## The pump -/

/-- The body of `twice run` on `q`: run the queue `q` twice. -/
def twiceBody (run q : Val) : Exp :=
  hl(v(&run) v(&q); v(&run) v(&q))

/-- `twice run` on `q` steps purely to its body. -/
theorem twice_beta (run q : Val) :
    hl(v(&(twice run)) v(&q)) -ᵖ-> twiceBody run q :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

/-- **The body of the pump is safe** from a queue handle, by `Poll` twice; the first run is
followed by the second, by an ordinary continuation. -/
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

/-- **The pump by registration**: its body polls the queue twice. -/
theorem registerPump (r : Registration H T put run) : Pump H T run where
  ready q := by
    apply r.register _ _ _ _ (twice_beta run q)
    intro Nm K reg S d J U send poll call embed self
    exact twiceBody_wp poll q

/-! ## The counter -/

/-- The body of `repeatInc put` on `(q, y)`: increment `y`, and put the counter back into `q`
with the same argument. -/
def repeatIncBody (put q : Val) (y : Loc) : Exp :=
  hl(snd(v(&(pair q y))) ← !snd(v(&(pair q y))) + #1;
     v(&put) (fst(v(&(pair q y)))) (v(&(repeatInc put)), v(&(pair q y))))

/-- `repeatInc put` on `(q, y)` steps purely to its body. -/
theorem repeatInc_beta (put q : Val) (y : Loc) :
    hl(v(&(repeatInc put)) v(&(pair q y))) -ᵖ-> repeatIncBody put q y :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

/-- What the counter of `(q, y)` owns: the queue handle, and the cell `y` holding an integer. -/
abbrev counterCapture (H : Handle PROP) (q : Val) (y : Loc) : PROP :=
  iprop(□ H q ∗ ∃ n : Int, y ↦ hl_val(#n))

/-- **The body of the counter is safe** from its capture: load, increment, store, and put the
task that `repost` makes from the capture restored with the incremented integer. -/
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

/-- **The counter by registration**: its body puts the counter back by the hypothesis that `D`
admits it again. -/
theorem registerCounter (r : Registration H T put run) : Counter H T put where
  ready q x := by
    apply r.register _ _ _ _ (repeatInc_beta put q x)
    intro Nm K reg S d J U send poll call embed self
    exact repeatIncBody_wp send q x self

/-! ## The adapter -/

/-- The body of `through` on `(x, a)`: load the function from `x` and call it on `a`. -/
def throughBody (x : Loc) (a : Val) : Exp :=
  hl((!fst(v(&(indirect x a)))) (snd(v(&(indirect x a)))))

/-- `through` on `(x, a)` steps purely to its body. -/
theorem through_beta (x : Loc) (a : Val) :
    hl(v(&through) v(&(indirect x a))) -ᵖ-> throughBody x a :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

/-- **The body of the adapter is safe** from the cell of the function and its task: load the
function, and call it by `Call`. It knows no queue and no function. -/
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

/-- **The adapter by registration**: its body calls the task that it wraps, embedded at the
instance. -/
theorem registerAdapter (r : Registration H T put run) : Adapter T where
  wrap x f a := by
    apply r.register _ _ _ _ (through_beta x a)
    intro Nm K reg S d J U send poll call embed self
    exact (sep_mono_right (embed f a)).trans (throughBody_wp call x f a)

end Modules.Providers
end NoStepIndex
