import NoStepIndex.Examples.ProgramLogic.Modules.QueueRegistration

/-! # A registration of two callbacks that submit each other

Two callbacks, `member put true` and `member put false`, on one argument that holds a queue `q`, a
cell `x` and both callbacks: each increments `x` and puts the other into `q`. Their preconditions
differ (`own`): the first needs the cell at an even integer, the second at an odd one, so the cell
passes from one to the other at each run. The bodies are proved once at every instance of the
program logic (`body_wp`), and the indexed rule over `Bool` makes both tasks together
(`register_pair`). On the queue by knowledge, a program puts the first into a queue and runs it,
safe from the empty heap (`main_safe`). See `docs/two-foundations.md` §5.

Main statements: `register_pair`, `main_safe` -/

noncomputable section

namespace NoStepIndex
namespace Modules.RegistrationPair
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Modules.Contracts Modules.Registration

/-! ## The two callbacks -/

/-- The member `b`: on `((q, x), (f, g))` it increments the cell `x` and puts the other member on
the same argument into the queue `q`, `g` for `true` and `f` for `false`. -/
def member (put : Val) : Bool → Val
  | true => hl_val(λ p, snd(fst(p)) ← !snd(fst(p)) + #1; v(&put) (fst(fst(p))) (snd(snd(p)), p))
  | false => hl_val(λ p, snd(fst(p)) ← !snd(fst(p)) + #1; v(&put) (fst(fst(p))) (fst(snd(p)), p))

/-- The body of the member `b` on the argument `p`. -/
def body (put p : Val) : Bool → Exp
  | true => hl(snd(fst(v(&p))) ← !snd(fst(v(&p))) + #1;
      v(&put) (fst(fst(v(&p)))) (snd(snd(v(&p))), v(&p)))
  | false => hl(snd(fst(v(&p))) ← !snd(fst(v(&p))) + #1;
      v(&put) (fst(fst(v(&p)))) (fst(snd(v(&p))), v(&p)))

/-- The member `b` on `p` steps purely to its body. -/
theorem member_beta (put p : Val) (b : Bool) : hl(v(&(member put b)) v(&p)) -ᵖ-> body put p b := by
  cases b <;> exact PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

/-- The argument of both members: the queue `q`, the cell `x` and the two members. -/
abbrev arg (put q : Val) (x : Loc) : Val :=
  hl_val(((&q, #x), (&(member put true), &(member put false))))

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {H : Handle PROP} {T : Contracts.Task PROP} {put run : Val}

/-- What the member `b` owns: the queue handle, and the cell `x` at an even integer for `true`,
at an odd one for `false`. -/
abbrev own (H : Handle PROP) (q : Val) (x : Loc) (b : Bool) : PROP :=
  iprop(□ H q ∗ ∃ n : Int, ⌜n % 2 = bif b then 0 else 1⌝ ∗ x ↦ hl_val(#n))

/-- The body of each member is safe from what it owns, at every instance where the other member
is admitted from what it owns: increment the cell, and put the other member. -/
theorem body_wp {Nm K : Type _} [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP}
    {J : CallSpec PROP Nm Exp Val} {U : Contracts.Task PROP} (send : Send (plainWp S d J) H U put)
    (q : Val) (x : Loc) (b : Bool) (other : own H q x (!b) ⊢ U (member put (!b)) (arg put q x)) :
    own H q x b ⊢ plainWp S d J (body put (arg put q x) b) (fun _ => iprop(True)) := by
  cases b <;>
  · simp only [Bool.not_true, Bool.not_false] at other
    unfold plainWp body
    iintro ⟨#Hq, %n, %hn, Hx⟩
    hl_pures
    hl_bind
    iapply gwp_load $$ Hx
    iintro Hx
    hl_pures
    hl_bind
    iapply gwp_store $$ Hx
    iintro Hx
    hl_pures
    iapply send.send q _ (arg put q x)
    isplitl []
    · iexact Hq
    isplitl [Hx]
    · iapply other
      isplitl []
      · iexact Hq
      iexists n + 1
      isplitr
      · ipureintro; simp only [Bool.cond_true, Bool.cond_false] at hn ⊢; omega
      · iexact Hx
    · itrivial

/-- The two members registered together over `Bool`: each is a task from what it owns. -/
theorem register_pair (r : GroupRegistration H T put run) (q : Val) (x : Loc) (b : Bool) :
    own H q x b ⊢ T (member put b) (arg put q x) :=
  r.register Bool (own H q x) (member put) (fun _ => arg put q x) (body put (arg put q x))
    (member_beta put _) (fun _ _ _ _ send _ _ _ self b => body_wp send q x b (self !b)) b

/-! ## On the queue by knowledge -/

open Modules.Queue
open QueueLibrary.Programs (putV runTaskV initV)

/-- The program: create a queue and a cell holding `#0`, put the member `true` into the queue,
and run it. -/
def main : Exp :=
  hl(let q := v(&initV) #(); let x := ref(#0);
    v(&putV) q (v(&(member putV true)),
      ((q, x), (v(&(member putV true)), v(&(member putV false)))));
    v(&runTaskV) q)

/-- The program is safe at what is known. -/
theorem main_wp : ⊢ Formula.World.theory.wp Formula.World.full main (fun _ => iprop(True)) := by
  unfold Formula.Theory.wp Formula.Theory.wpAt main
  hl_bind
  iapply (start Formula.World.theory).start
  iintro %q #Hq
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %x Hx
  hl_pures
  iapply pwp_seq
  iapply (send Formula.World.theory).send q (member putV true) (arg putV q x)
  isplitl []
  · iexact Hq
  isplitl [Hx]
  · iapply register_pair QueueRegistration.groupRegistration q x true
    isplitl []
    · iexact Hq
    iexists 0
    isplitr
    · ipureintro; rfl
    · iexact Hx
  · hl_pures
    iapply (poll Formula.World.theory).poll q
    iexact Hq

/-- From the empty heap no thread of the program is ever stuck. -/
theorem main_safe (es : List Exp) (σ : State)
    (steps : ([main], (default : State)) -·->ₜₚ* (es, σ)) : ∀ e ∈ es, NotStuck (e, σ) :=
  (pwp_adequacy_heap (S := Formula.World.domain) (φ := fun _ => True) main_wp es σ steps).1

end Modules.RegistrationPair
end NoStepIndex

end
