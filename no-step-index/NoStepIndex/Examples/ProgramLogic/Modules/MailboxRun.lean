module

public import NoStepIndex.Examples.ProgramLogic.Modules.Mailbox

/-! # The mailbox runs its tasks

The operations `Poll` and `Call` of the mailbox of `Examples/ProgramLogic/Modules/Mailbox.lean`. A
task is a job of a closed grammar, so it runs by induction on the job, given a rule for running
the queue (`invoke`). `run` loops through the pumps, so `Poll` is proved by the coinduction of the
weakest precondition (`gwp_cofix_map`), with the hypothesis as that rule. No knowledge is
used: the loop is in the proof of the operation only. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Modules.MailboxRun
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Modules.Contracts Modules.Mailbox

/-- A coinduction hypothesis of the weakest precondition of the mailbox. -/
abbrev Hyp := NSet (IName Nat) × Exp × (Val → WProp) → WProp

/-- The postcondition `True`. -/
abbrev ok : Val → WProp := fun _ => iprop(True)

/-- A job runs at the coinduction hypothesis `g`, given that the queues run at `g`. -/
theorem invoke (g : Hyp)
    (useRun : ∀ q, □ isQueue q ⊢ gwp domain (dec slotInterp) ∅ g g domain hl(v(&run) v(&q)) ok)
    (j : Job) :
    capture j ⊢ gwp domain (dec slotInterp) ∅ g g domain hl(v(&(func j)) v(&(arg j))) ok := by
  induction j with
  | pump q =>
    rw [capture, func, arg]
    iintro #Hq
    hl_rec
    iapply gwp_seq
    iapply gwp_wand (Φ := ok)
    isplitl []
    · iapply useRun q $$ Hq
    iintro %v -
    iapply useRun q $$ Hq
  | inc q l =>
    rw [capture, func, arg]
    iintro ⟨#Hq,%n,Hl⟩
    hl_rec
    hl_pures
    hl_bind
    iapply gwp_load $$ Hl
    iintro Hl
    hl_pures
    hl_bind
    iapply gwp_store $$ Hl
    iintro Hl
    hl_pures
    iapply gwp_of_pwp
    iapply gwp_of_pwp_bot
    iapply send.send q (repeatInc put) (counterArg q l) ok
    isplitl []
    · iexact Hq
    isplitl [Hl]
    · iapply counter.ready
      isplitl []
      · iexact Hq
      · iexists (n+1); iexact Hl
    · itrivial
  | wrap l j ih =>
    rw [capture,func,arg]
    iintro ⟨Hl,Hj⟩
    hl_rec
    hl_pures
    hl_bind
    iapply gwp_load $$ Hl
    iintro -
    hl_pures
    iapply ih $$ Hj

/-- Running a queue, by coinduction: the coinduction hypothesis is the rule for running the
queue. -/
theorem poll : Poll closedWp isQueue run where
  poll q := by
    unfold closedWp plain
    refine gwp_cofix_map (α := Val) (P := fun q => iprop(□ isQueue q)) (E := fun _ => domain)
      (e := fun q => hl(v(&run) v(&q))) (Φ := fun _ => ok)
      (fun g _ hg q => ?_) q
    have useRun (q' : Val) :
        □ isQueue q' ⊢ gwp domain (dec slotInterp) ∅ g g domain hl(v(&run) v(&q')) ok :=
      (hg q').trans gwp_base
    change □ isQueue q ⊢ pwp domain (dec slotInterp) ∅ g domain hl(v(&run) v(&q)) ok
    iintro #Hq
    icases Hq with ⟨%l,%h,#Hinv⟩
    subst q
    hl_rec_release
    hl_pures
    hl_bind
    imod slotInv_acc l $$ Hinv with ⟨(Hl|⟨%f,%a,Hl,Ht⟩),Hclose⟩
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

theorem call : Call closedWp isTask where
  call f a := by
    iintro ⟨%j,%hj,Hj⟩
    rcases hj with ⟨rfl,rfl⟩
    iapply invoke ⊥ poll.poll j $$ Hj

end Modules.MailboxRun
end NoStepIndex

end
