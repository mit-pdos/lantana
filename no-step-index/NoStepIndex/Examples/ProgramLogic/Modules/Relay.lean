import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # Two callbacks that need each other

Two callbacks, written by two authors, that hand a private cell back and forth through the queue.
A packet carries the queue `q`, the two functions `f` and `g`, and the cell `x`; neither callback
names the other: each finds its partner in the packet.

    left  packet := run q; put q (g, packet)
    right packet := x ← !x + 1; put q (f, packet)

Each body is proved assuming that its partner is a task: `left` from `owns H q x ⊢ T g packet`,
`right` from `owns H q x ⊢ T f packet`, where `owns H q x` is the queue handle and the cell. Each
hands the cell to its partner; neither assumes the weakest precondition of the other. The two proofs
see only the contracts (`Poll` and `Send`,
`NoStepIndex/Examples/ProgramLogic/Modules/Contracts.lean`), at the plain weakest precondition of
any registry, domain, decoder and interface, and any task predicate `T`. Neither can be registered
before the other; `NoStepIndex/Examples/ProgramLogic/Modules/RelayPair.lean` registers them
together.

| Statement | Here |
|---|---|
| `left put run` on `a` steps purely to its body | `left_beta` |
| the body of `left` runs the queue and puts the partner, from `owns H q x` | `leftBody_wp` |
| `right put` on `a` steps purely to its body | `right_beta` |
| the body of `right` increments the cell and puts the partner | `rightBody_wp` | -/

noncomputable section

namespace NoStepIndex
namespace Modules.Relay
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

/-- The packet of the two callbacks: the queue `q`, the functions `f` and `g`, the cell `x`. -/
abbrev packet (q f g : Val) (x : Loc) : Val := hl_val((&q, ((&f,&g),#x)))

/-- The left callback: run the queue of the packet, then put the second function of the packet
with the packet. -/
def left (put run : Val) : Val := hl_val(λ p,
  v(&run) (fst(p)); v(&put) (fst(p)) (snd(fst(snd(p))),p))

/-- The body of `left put run` on `a`. -/
def leftBody (put run a : Val) : Exp :=
  hl(v(&run) (fst(v(&a))); v(&put) (fst(v(&a))) (snd(fst(snd(v(&a)))),v(&a)))

/-- The right callback: increment the cell of the packet, then put the first function of the
packet with the packet. -/
def right (put : Val) : Val := hl_val(λ p,
  snd(snd(p)) ← !snd(snd(p)) + #1; v(&put) (fst(p)) (fst(fst(snd(p))),p))

/-- The body of `right put` on `a`. -/
def rightBody (put a : Val) : Exp :=
  hl(snd(snd(v(&a))) ← !snd(snd(v(&a))) + #1;
    v(&put) (fst(v(&a))) (fst(fst(snd(v(&a)))),v(&a)))

/-- `left put run` on `a` steps purely to its body. -/
theorem left_beta (put run a : Val) :
    hl(v(&(left put run)) v(&a)) -ᵖ-> leftBody put run a :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

/-- `right put` on `a` steps purely to its body. -/
theorem right_beta (put a : Val) :
    hl(v(&(right put)) v(&a)) -ᵖ-> rightBody put a :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

section
variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]

/-- What the packet's callback owns: the queue handle, and the cell holding an integer. -/
abbrev owns (H : Handle PROP) (q : Val) (x : Loc) : PROP :=
  iprop(□ H q ∗ ∃ n : Int, x ↦ hl_val(#n))
end

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {Nm K : Type _} [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP}
  {J : Iface PROP Nm Exp Val} {H : Handle PROP} {T : Task PROP} {put run : Val}

/-- **The body of `left` is safe** from what it owns, if its partner `g` is a task from the
same: run the queue, framing the cell, then put the partner with the packet. -/
theorem leftBody_wp (send : Send (plainWp S d J) H T put) (poll : Poll (plainWp S d J) H run)
    (q f g : Val) (x : Loc) (partner : owns H q x ⊢ T g (packet q f g x)) :
    owns H q x ⊢ plainWp S d J (leftBody put run (packet q f g x)) (fun _ => iprop(True)) := by
  unfold plainWp leftBody
  iintro ⟨#Hq,Hy⟩
  hl_pures
  iapply pwp_seq
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply poll.poll q
    iexact Hq
  iintro %v -
  hl_pures
  iapply send.send q g (packet q f g x)
  isplitl []
  · iexact Hq
  isplitl [Hy]
  · iapply partner
    isplitl []
    · iexact Hq
    iexact Hy
  · itrivial

/-- **The body of `right` is safe** from what it owns, if its partner `f` is a task from the
same: increment the cell, then put the partner with the packet. -/
theorem rightBody_wp (send : Send (plainWp S d J) H T put)
    (q f g : Val) (x : Loc) (partner : owns H q x ⊢ T f (packet q f g x)) :
    owns H q x ⊢ plainWp S d J (rightBody put (packet q f g x)) (fun _ => iprop(True)) := by
  unfold plainWp rightBody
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
  iapply send.send q f (packet q f g x)
  isplitl []
  · iexact Hq
  isplitl [Hy]
  · iapply partner
    isplitl []
    · iexact Hq
    iexists n+1
    iexact Hy
  · itrivial

end Modules.Relay
end NoStepIndex
