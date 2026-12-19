module

public import NoStepIndex.Tests.ProgramLogic.Modules.Contracts
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.Inv.Invariants

/-! # The mailbox: a second backend

A test of the weakest precondition of the tower at a family of labels of its own, whose
interpretation is stratified (`slotInterp_stratified`), with a loop by coinduction
(`gwp_cofix_map`): an implementation of the contracts of the queue (`Contracts.lean`), with an
invariant per queue and no knowledge (`docs/two-foundations.md` §5): one heap cell per
queue, the mailbox, in which `put` writes a task and from which `run` takes the waiting task, if
any, and calls it. A task is the ownership of a job of a closed grammar (`Job`), so the three
providers are tasks by definition and no other callback is
(`Limits/ProgramLogic/MailboxLimit.lean`), and a task runs by induction on its job,
given a rule for running the queue (`invoke`). `run` loops through the pumps, so `Poll` is proved
by the coinduction of the weakest precondition (`gwp_cofix_map`), with the hypothesis as that
rule: the loop is in the proof of the operation only. The body of the invariant of a mailbox holds
resources only, which fit at rank `1`, so the interpretation of its labels is stratified
(`slotInterp`). `put` drops a task that is still waiting: the contracts are of safety, and say
nothing of delivery.

The invariant of a mailbox has the rank `0` and the namespace of every name (`slotInv`). The
operations hold under every bound `β` that contains the rank `0`, at the full mask, from which
each operation opens the invariant of its mailbox: the side conditions of the rules of invariants
are `RankIn 0 β`, found by instance search, and `NSet.univ ⊆ NSet.univ`. A closed run takes the
top, which contains every rank. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Modules.Mailbox
open Iris.BI
open Iris.HeapLang (Loc Exp Val)
open Ordinals (Ordinal)
open HeapLangNotation
open Modules.Contracts

/-- Create a queue: allocate an empty mailbox. -/
def init : Val := hl_val(λ _, let l := ref(injl(#())); l)

/-- Put a task into a queue: write it into the mailbox. -/
def put : Val := hl_val(λ q t, q ← injr(t))

/-- Run a queue: empty the mailbox, and call the task that was waiting there, if any. -/
def run : Val := hl_val(λ q, match xchg(q, injl(#())) with
  | injl(_) => #()
  | injr(t) => (fst(t)) (snd(t)))

/-! ## The world -/

/-- The labels of every rank: the mailboxes; there is no native label. -/
inductive SlotU (_ : Type 1) : Type 1 where
  /-- The label of the mailbox `l`. -/
  | slot (l : Loc)

/-- The ghost state: invariants whose labels are mailboxes. -/
abbrev SlotGF : Type 1 → Type 1 := Over SlotU RegF

/-- The propositions: the tower at the ordinals, over the heap, with the ghost state `SlotGF`. -/
abbrev WProp := iProp (HeapBase Unit) SlotGF

/-- The invariant of the mailbox `l`, at rank `0`, in the namespace of every name. -/
abbrev slotInv (l : Loc) : WProp := invAt NSet.univ 0 (SlotU.slot l)

/-- The handle of a queue: `q` is a mailbox `#l`, with its invariant. -/
abbrev isQueue (q : Val) : WProp := iprop(∃ l : Loc, ⌜q = hl_val(#l)⌝ ∗ slotInv l)

/-! ## The tasks -/

/-- The jobs: a pump on a queue, a counter on a queue and a cell, an adapter around a job. -/
inductive Job where
  /-- The pump on the queue `q`. -/
  | pump (q : Val)
  /-- The counter on the queue `q` and the cell `l`. -/
  | counter (q : Val) (l : Loc)
  /-- The adapter of the cell `l`, which holds the function of the job `j`. -/
  | adapter (l : Loc) (j : Job)

/-- The function of a job. -/
def func : Job → Val
  | .pump _ => twice run
  | .counter _ _ => repeatInc put
  | .adapter _ _ => through

/-- The argument of a job. -/
def arg : Job → Val
  | .pump q => q
  | .counter q l => counterArg q l
  | .adapter l j => adapterArg l (arg j)

/-- What a job owns: the handle of its queue; and the cell of a counter, or the cell of an
adapter with what the inner job owns. -/
def capture : Job → WProp
  | .pump q => iprop(□ isQueue q)
  | .counter q l => counterCapture isQueue q l
  | .adapter l j => iprop(l ↦ func j ∗ capture j)

/-- The tasks: `f a` is the call of a job, with what the job owns. -/
abbrev isTask (f a : Val) : WProp := iprop(∃ j : Job, ⌜f = func j ∧ a = arg j⌝ ∗ capture j)

/-- The body of the invariant of the mailbox `l`: empty, or holding a task. -/
abbrev body (l : Loc) : WProp :=
  iprop((l ↦ hl_val(injl(#()))) ∨ ∃ f a : Val, l ↦ hl_val(injr((&f,&a))) ∗ isTask f a)

/-- The interpretation of the labels: the label of the mailbox `l` at rank `0` is its body; a
label of a higher rank is `False`. -/
def slotInterp (r : Ordinal.{0}) : LabelAt (HeapBase Unit) SlotGF SlotU r → WProp
  | .slot l => if r = 0 then body l else iprop(False)

/-- At the rank `0` the label of the mailbox `l` reads as its body. -/
theorem slotInterp_zero (l : Loc) : slotInterp 0 (SlotU.slot l) = body l :=
  ite_eq_left rfl

theorem fits_isQueue (q : Val) : Fits 1 (isQueue q) :=
  Fits.exists fun _ => (fits_pure 1 _).sep HasRank.fits

theorem fits_capture (j : Job) : Fits 1 (capture j) := by
  induction j with
  | pump q => exact (fits_isQueue q).intuitionistically
  | counter q l =>
    exact (fits_isQueue q).intuitionistically.sep (Fits.exists fun _ => fits_pointsTo 1 _ _)
  | adapter l j ih => exact (fits_pointsTo 1 _ _).sep ih

theorem fits_isTask (f a : Val) : Fits 1 (isTask f a) :=
  Fits.exists fun j => (fits_pure 1 _).sep (fits_capture j)

/-- The interpretation of the labels is stratified: the body of a mailbox fits at rank `1`. -/
instance slotInterp_stratified : Stratified slotInterp where
  fits r x := by
    cases x with
    | slot l =>
      by_cases h : r = 0
      · subst h
        rw [slotInterp_zero]
        exact (fits_pointsTo 1 _ _).or (Fits.exists fun f => Fits.exists fun a =>
          (fits_pointsTo 1 _ _).sep (fits_isTask f a))
      · rw [slotInterp, ite_eq_right h]
        exact fits_false _

theorem pump : Pump isQueue isTask run where
  ready q := by
    iintro Hq
    iexists Job.pump q
    isplitr
    · ipureintro; exact ⟨rfl,rfl⟩
    · rw [capture]; iexact Hq

theorem counter : Counter isQueue isTask put where
  ready q l := by
    iintro Hl
    iexists Job.counter q l
    isplitr
    · ipureintro; exact ⟨rfl,rfl⟩
    · rw [capture]; iexact Hl

/-- The adapter makes a task: the job `adapter l j`, around the job `j` of the task that it
wraps. -/
theorem adapter : Adapter isTask where
  wrap l f a := by
    iintro ⟨Hl, %j, %h, Hj⟩
    rcases h with ⟨rfl,rfl⟩
    iexists Job.adapter l j
    isplitr
    · ipureintro; exact ⟨rfl,rfl⟩
    · rw [capture]; iframe

/-! ## The operations -/

/-- The program logic of the mailbox under the bound `β`: the plain weakest precondition under
`β`, at the decoder of `slotInterp`, against the empty call specification. -/
abbrev closedWp (β : Bound Ordinal.{0}) : Wp WProp := plain β (dec slotInterp) ∅

section Bound
variable {β : Bound Ordinal.{0}} [RankIn 0 β]

/-- Opening the invariant of a mailbox takes every name, under a bound that contains its rank. -/
theorem slotInv_acc (l : Loc) :
    slotInv l ⊢ fupd β (dec slotInterp) NSet.univ (NSet.univ \ NSet.univ)
      iprop(body l ∗
        (body l -∗ fupd β (dec slotInterp) (NSet.univ \ NSet.univ) NSet.univ emp)) := by
  have h := invAt_acc (D := slotInterp) (β := β) (E := NSet.univ) (N := NSet.univ) (r := 0)
    (SlotU.slot l) (NSet.subset_univ _)
  rwa [slotInterp_zero] at h

/-- Allocating the invariant of a mailbox from its body, under a bound that contains its rank. -/
theorem slotInv_alloc (l : Loc) :
    body l ⊢ fupd β (dec slotInterp) NSet.univ NSet.univ (slotInv l) := by
  have h := invAt_alloc (D := slotInterp) (β := β) (E := NSet.univ) (r := 0) (SlotU.slot l)
    NSet.univ
  rwa [slotInterp_zero] at h

theorem start : Start (closedWp β) isQueue init where
  start Φ := by
    iintro HΦ
    wp_rec
    wp_pures
    wp_bind
    iapply gwp_alloc
    iintro %l Hl
    imod slotInv_alloc l $$ [Hl] with #Hinv
    · ileft; iexact Hl
    wp_pures
    iapply HΦ
    imodintro
    iexists l
    iframe Hinv
    ipureintro; rfl

theorem send : Send (closedWp β) isQueue isTask put where
  send q f a Φ := by
    iintro ⟨#Hq,Ht,HΦ⟩
    icases Hq with ⟨%l,%h,#Hinv⟩
    subst q
    wp_rec
    wp_pures
    imod slotInv_acc l $$ Hinv with ⟨(Hl|⟨%f',%a',Hl,-⟩),Hclose⟩
    all_goals
      iapply gwp_store $$ Hl
      iintro Hl
      imod Hclose $$ [Hl Ht]
      · iright; iexists f,a; iframe
      imodintro
      iexact HΦ

/-- The postcondition `True`. -/
abbrev ok : Val → WProp := fun _ => iprop(True)

/-- A job runs at the coinduction hypothesis `g`, given that the queues run at `g`. The bodies of
the callbacks are proved here: the mailbox is verified apart from the providers of its jobs. -/
theorem invoke (g : Conf (HeapBase Unit) SlotGF Exp Val → WProp)
    (useRun : ∀ q,
      □ isQueue q ⊢ gwp β (dec slotInterp) ∅ g g NSet.univ hl(v(&run) v(&q)) ok)
    (j : Job) :
    capture j ⊢
      gwp β (dec slotInterp) ∅ g g NSet.univ hl(v(&(func j)) v(&(arg j))) ok := by
  induction j with
  | pump q =>
    rw [capture, func, arg]
    iintro #Hq
    wp_rec
    wp_bind
    iapply gwp_wand (Φ := ok)
    isplitl []
    · iapply useRun q $$ Hq
    iintro %v -
    wp_pures
    iapply useRun q $$ Hq
  | counter q l =>
    rw [capture, func, arg]
    iintro ⟨#Hq,%n,Hl⟩
    wp_rec
    wp_pures
    wp_bind
    iapply gwp_load $$ Hl
    iintro Hl
    wp_pures
    wp_bind
    iapply gwp_store $$ Hl
    iintro Hl
    wp_pures
    iapply gwp_of_pwp
    iapply gwp_of_pwp_bot
    iapply send.send q (repeatInc put) (counterArg q l) ok
    iframe Hq
    isplitl [Hl]
    · iapply counter.ready
      isplitl []
      · iexact Hq
      · iexists (n+1); iexact Hl
    · itrivial
  | adapter l j ih =>
    rw [capture,func,arg]
    iintro ⟨Hl,Hj⟩
    wp_rec
    wp_pures
    wp_bind
    iapply gwp_load $$ Hl
    iintro -
    wp_pures
    iapply ih $$ Hj

/-- Running a queue, by coinduction: the coinduction hypothesis is the rule for running the
queue. -/
theorem poll : Poll (closedWp β) isQueue run where
  poll q := by
    refine gwp_cofix_map (α := Val) (P := fun q => iprop(□ isQueue q)) (E := fun _ => NSet.univ)
      (e := fun q => hl(v(&run) v(&q))) (Φ := fun _ => ok)
      (fun g _ hg q => ?_) q
    have useRun (q' : Val) :
        □ isQueue q' ⊢ gwp β (dec slotInterp) ∅ g g NSet.univ hl(v(&run) v(&q')) ok :=
      (hg q').trans gwp_base
    change □ isQueue q ⊢ pwp β (dec slotInterp) ∅ g NSet.univ hl(v(&run) v(&q)) ok
    iintro #Hq
    icases Hq with ⟨%l,%h,#Hinv⟩
    subst q
    wp_rec
    wp_pures
    wp_bind
    imod slotInv_acc l $$ Hinv with ⟨(Hl|⟨%f,%a,Hl,Ht⟩),Hclose⟩
    all_goals
      iapply gwp_xchg $$ Hl
      iintro Hl
      imod Hclose $$ [Hl]
      · ileft; iexact Hl
      imodintro
      wp_pures
    · itrivial
    · icases Ht with ⟨%j,%hj,Hj⟩
      rcases hj with ⟨rfl,rfl⟩
      iapply invoke g useRun j $$ Hj

theorem call : Call (closedWp β) isTask where
  call f a := by
    iintro ⟨%j,%hj,Hj⟩
    rcases hj with ⟨rfl,rfl⟩
    iapply invoke ⊥ poll.poll j $$ Hj

end Bound

end Tests.ProgramLogic.Modules.Mailbox
end NoStepIndex

end
