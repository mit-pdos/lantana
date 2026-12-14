import NoStepIndex.Examples.ProgramLogic.Modules.Mailbox

/-! # The mailbox runs its tasks

The operations `Poll` and `Call` of the mailbox of
`NoStepIndex/Examples/ProgramLogic/Modules/Mailbox.lean`. A task is a job of the closed grammar, so
running one is an induction on the job (`invoke`), given a rule for running the queue: a pump runs
the queue twice, a counter increments its cell and puts itself back by `send`, an adapter loads the
function of the inner job and runs that job. `run` itself loops, through the pumps, so `Poll` is
proved by the coinduction of the weakest precondition (`gwp_cofix_indexed`): `run q` takes a step,
empties the mailbox by an atomic exchange, closes the invariant, and runs the task that it took,
with the coinduction hypothesis as its rule for running the queue. No knowledge is used: the loop is
in the proof of the operation only.

| Statement | Here |
|---|---|
| a job runs, given a rule for running the queue | `invoke` |
| `run q` is safe on a queue | `poll` |
| a task is safe to run | `call` | -/

noncomputable section

namespace NoStepIndex
namespace Modules.Mailbox
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-- A coinduction hypothesis of the weakest precondition of the mailbox. -/
abbrev Hyp := NSet (IName Nat) × Exp × (Val → Logic) → Logic

/-- The postcondition `True`. -/
abbrev ok : Val → Logic := fun _ => iprop(True)

/-- **A job runs**, at the coinduction hypothesis `g`, given that the queues run at `g`: by
induction on the job. -/
theorem invoke (g : Hyp)
    (useRun : ∀ q, □ isQueue q ⊢ gwp domain (dec slotDec) ∅ g g domain hl(v(&run) v(&q)) ok)
    (j : Job) :
    cap j ⊢ gwp domain (dec slotDec) ∅ g g domain hl(v(&(func j)) v(&(arg j))) ok := by
  induction j with
  | pump q =>
    rw [cap, func, arg]
    iintro #Hq
    hl_rec
    iapply gwp_seq
    iapply gwp_wand (Φ := ok)
    isplitl []
    · iapply useRun q $$ Hq
    iintro %v -
    iapply useRun q $$ Hq
  | inc q x =>
    rw [cap, func, arg]
    iintro ⟨#Hq,%n,Hx⟩
    hl_rec
    hl_pures
    hl_bind
    iapply gwp_load $$ Hx
    iintro Hx
    hl_pures
    hl_bind
    iapply gwp_store $$ Hx
    iintro Hx
    hl_pures
    iapply gwp_of_pwp
    iapply pwp_of_bot
    iapply send.send q (repeatInc put) (pair q x) ok
    isplitl []
    · iexact Hq
    isplitl [Hx]
    · iapply counter.ready
      isplitl []
      · iexact Hq
      · iexists (n+1); iexact Hx
    · itrivial
  | wrap x j ih =>
    rw [cap,func,arg]
    iintro ⟨Hx,Hj⟩
    hl_rec
    hl_pures
    hl_bind
    iapply gwp_load $$ Hx
    iintro -
    hl_pures
    iapply ih $$ Hj

/-- **Running a queue**, by coinduction: exchange the mailbox for an empty one, close the
invariant, and run the task that was waiting, if any, with the coinduction hypothesis as the
rule for running the queue. -/
theorem poll : Poll closedWp isQueue run where
  poll q := by
    unfold closedWp plainWp
    refine gwp_cofix_indexed (A := Val) (I := fun q => iprop(□ isQueue q)) (E := fun _ => domain)
      (e := fun q => hl(v(&run) v(&q))) (Φ := fun _ => ok)
      (fun g _ hg q => ?_) q
    have useRun (v : Val) :
        □ isQueue v ⊢ gwp domain (dec slotDec) ∅ g g domain hl(v(&run) v(&v)) ok :=
      (hg v).trans gwp_base
    show □ isQueue q ⊢ pwp domain (dec slotDec) ∅ g domain hl(v(&run) v(&q)) ok
    iintro #Hq
    icases Hq with ⟨%l,%h,#Hi⟩
    subst q
    hl_rec_release
    hl_pures
    hl_bind
    imod access l $$ Hi with ⟨(Hl|⟨%f,%a,Hl,Ht⟩),Hclose⟩
    all_goals
      iapply gwp_xchg $$ Hl
      iintro Hl
      imod Hclose $$ [Hl]
      · ileft; iexact Hl
      imodintro
      hl_pures
    · hl_value
      itrivial
    · icases Ht with ⟨%j,%hj,Hj⟩
      rcases hj with ⟨rfl,rfl⟩
      iapply invoke g useRun j $$ Hj

/-- **Running a task**: the job of the task runs, with `poll` as the rule for running the
queue. -/
theorem call : Call closedWp isTask where
  call f a := by
    iintro ⟨%j,%hj,Hj⟩
    rcases hj with ⟨rfl,rfl⟩
    iapply invoke ⊥ poll.poll j $$ Hj

end Modules.Mailbox
end NoStepIndex
