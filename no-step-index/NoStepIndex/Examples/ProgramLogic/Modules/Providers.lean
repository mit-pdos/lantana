module

public import NoStepIndex.Examples.ProgramLogic.Modules.Registration

/-! # Three providers by registration

The pump, the counter and the adapter of `Examples/ProgramLogic/Modules/Contracts.lean`, each made
a task by one use of the registration rule from the proof of the body of its callback
(`docs/two-foundations.md` §5). A body is proved from the contracts alone, at the plain weakest
precondition of any registry, domain, decoder and interface; each uses one hypothesis of the rule:
the pump polls the queue (`Poll`), the counter puts itself back because its resource admits it
again (`Send`), and the adapter calls the task it wraps, embedded at the instance (`Call`). -/

@[expose] public noncomputable section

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

theorem twice_beta (run q : Val) :
    hl(v(&(twice run)) v(&q)) -ᵖ-> twiceBody run q :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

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

theorem repeatInc_beta (put q : Val) (y : Loc) :
    hl(v(&(repeatInc put)) v(&(pair q y))) -ᵖ-> repeatIncBody put q y :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

/-- What the counter of `(q, y)` owns: the queue handle, and the cell `y` holding an integer. -/
abbrev counterCapture (H : Handle PROP) (q : Val) (y : Loc) : PROP :=
  iprop(□ H q ∗ ∃ n : Int, y ↦ hl_val(#n))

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

theorem registerCounter (r : Registration H T put run) : Counter H T put where
  ready q x := by
    apply r.register _ _ _ _ (repeatInc_beta put q x)
    intro Nm K reg S d J U send poll call embed self
    exact repeatIncBody_wp send q x self

/-! ## The adapter -/

/-- The body of `through` on `(x, a)`: load the function from `x` and call it on `a`. -/
def throughBody (x : Loc) (a : Val) : Exp :=
  hl((!fst(v(&(indirect x a)))) (snd(v(&(indirect x a)))))

theorem through_beta (x : Loc) (a : Val) :
    hl(v(&through) v(&(indirect x a))) -ᵖ-> throughBody x a :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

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

theorem registerAdapter (r : Registration H T put run) : Adapter T where
  wrap x f a := by
    apply r.register _ _ _ _ (through_beta x a)
    intro Nm K reg S d J U send poll call embed self
    exact (sep_mono_right (embed f a)).trans (throughBody_wp call x f a)

end Modules.Providers
end NoStepIndex

end
