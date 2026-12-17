module

public import NoStepIndex.Examples.ProgramLogic.Modules.Registration

/-! # Three providers by registration

The pump, the counter and the adapter of `Examples/ProgramLogic/Modules/Contracts.lean`, each made
a task by one use of the registration rule from the proof of the body of its callback
(`docs/two-foundations.md` §5). A body is proved from the contracts alone, at the plain weakest
precondition of any registry, domain, decoder and call specification; each uses one hypothesis of
the rule: the pump polls the queue (`Poll`), the counter puts itself back because its resource
admits it again (`Send`), and the adapter calls the task it wraps, embedded at the instance
(`Call`). -/

@[expose] public noncomputable section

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
  purePrimStep_beta

theorem twiceBody_wp (poll : Poll (plain S d J) H run) (q : Val) :
    □ H q ⊢ plain S d J (twiceBody run q) (fun _ => iprop(True)) := by
  unfold plain twiceBody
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
    intro Nm K reg S d J T' send poll call embed self
    exact twiceBody_wp poll q

/-! ## The counter -/

/-- The body of `repeatInc put` on `(q, l)`: increment the cell `l`, and put the counter back
into `q` with the same argument. -/
def repeatIncBody (put q : Val) (l : Loc) : Exp :=
  hl(snd(v(&(counterArg q l))) ← !snd(v(&(counterArg q l))) + #1;
     v(&put) (fst(v(&(counterArg q l)))) (v(&(repeatInc put)), v(&(counterArg q l))))

theorem repeatInc_beta (put q : Val) (l : Loc) :
    hl(v(&(repeatInc put)) v(&(counterArg q l))) -ᵖ-> repeatIncBody put q l :=
  purePrimStep_beta

/-- What the counter of `(q, l)` owns: the queue handle, and the cell `l` holding an integer. -/
abbrev counterCapture (H : Handle PROP) (q : Val) (l : Loc) : PROP :=
  iprop(□ H q ∗ ∃ n : Int, l ↦ hl_val(#n))

theorem repeatIncBody_wp (send : Send (plain S d J) H T put) (q : Val) (l : Loc)
    (repost : counterCapture H q l ⊢ T (repeatInc put) (counterArg q l)) :
    counterCapture H q l ⊢ plain S d J (repeatIncBody put q l) (fun _ => iprop(True)) := by
  unfold plain repeatIncBody
  iintro ⟨#Hq,%n,Hl⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hl
  iintro Hl
  hl_pures
  hl_bind
  iapply gwp_store $$ Hl
  iintro Hl
  hl_pures
  iapply send.send q (repeatInc put) (counterArg q l)
  isplitl []
  · iexact Hq
  isplitl [Hl]
  · iapply repost
    isplitl []
    · iexact Hq
    iexists n+1
    iexact Hl
  · itrivial

theorem registerCounter (r : Registration H T put run) : Counter H T put where
  ready q l := by
    apply r.register _ _ _ _ (repeatInc_beta put q l)
    intro Nm K reg S d J T' send poll call embed self
    exact repeatIncBody_wp send q l self

/-! ## The adapter -/

/-- The body of `through` on `(l, a)`: load the function from the cell `l` and call it on `a`. -/
def throughBody (l : Loc) (a : Val) : Exp :=
  hl((!fst(v(&(adapterArg l a)))) (snd(v(&(adapterArg l a)))))

theorem through_beta (l : Loc) (a : Val) :
    hl(v(&through) v(&(adapterArg l a))) -ᵖ-> throughBody l a :=
  purePrimStep_beta

theorem throughBody_wp (call : Call (plain S d J) T) (l : Loc) (f a : Val) :
    l ↦ f ∗ T f a ⊢ plain S d J (throughBody l a) (fun _ => iprop(True)) := by
  unfold plain throughBody
  iintro ⟨Hl, Ht⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hl
  iintro -
  iapply call.call f a
  iexact Ht

theorem registerAdapter (r : Registration H T put run) : Adapter T where
  wrap l f a := by
    apply r.register _ _ _ _ (through_beta l a)
    intro Nm K reg S d J T' send poll call embed self
    exact (sep_mono_right (embed f a)).trans (throughBody_wp call l f a)

end Modules.Providers
end NoStepIndex

end
