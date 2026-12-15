module

public import NoStepIndex.Examples.ProgramLogic.Modules.Contracts
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.InvTower.Invariants

/-! # The mailbox: a second backend

A second implementation of the contracts of the queue, written apart from the queue by knowledge,
on ranks alone (`docs/two-foundations.md` §5): one mailbox cell per queue, in which `put` writes a
task and from which `run` takes the waiting task, if any, and calls it. A task is the ownership of
a job of a closed grammar (`Job`), so the three providers are tasks by definition and no other
callback is (`Examples/ProgramLogic/Modules/MailboxLimit.lean`). The body of the invariant of a
mailbox holds resources only, which fit at rank `1`, so its decoder is stratified (`slotDec`).
This file gives `Start`, `Send` and the providers; `Examples/ProgramLogic/Modules/MailboxRun.lean`
gives `Poll` and `Call`. `put` drops a task that is still waiting: the contracts are of safety,
and say nothing of delivery. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Modules.Mailbox
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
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

/-- The labels of every rank: the mailboxes; there is no native label. -/
inductive SlotU (_ : Type) where
  /-- The label of the mailbox `l`. -/
  | slot (l : Loc)

/-- The ghost state: invariants whose labels are mailboxes. -/
abbrev SlotGF : Type → Type := Over SlotU RegF

/-- The propositions: the tower at the ranks `Nat`, over the heap, with the ghost state
`SlotGF`. -/
abbrev Logic := IProp Nat (HeapBase Unit) SlotGF

/-- The domain of the program logic: the names of rank `0`. -/
abbrev domain : NSet (IName Nat) := below 1

/-- The namespace of the mailboxes: every name of rank `0`. -/
abbrev ns : NSet (IName Nat) := nspace 0 NSet.univ

theorem sub : NSet.Subset ns domain := nspace_subset_below (Rank.lt_succ 0)

/-- The invariant of the mailbox `l`. -/
abbrev ownSlot (l : Loc) : Logic := invAt NSet.univ 0 (SlotU.slot l)

/-- The handle of a queue: `q` is a mailbox `#l`, with its invariant. -/
abbrev isQueue (q : Val) : Logic := iprop(∃ l : Loc, ⌜q = hl_val(#l)⌝ ∗ ownSlot l)

/-- The jobs: a pump on a queue, a counter on a queue and a cell, an adapter around a job. -/
inductive Job where
  /-- The pump on the queue `q`. -/
  | pump (q : Val)
  /-- The counter on the queue `q` and the cell `x`. -/
  | inc (q : Val) (x : Loc)
  /-- The adapter of the cell `x`, which holds the function of the job `j`. -/
  | wrap (x : Loc) (j : Job)

/-- The function of a job. -/
def func : Job → Val
  | .pump _ => twice run
  | .inc _ _ => repeatInc put
  | .wrap _ _ => through

/-- The argument of a job. -/
def arg : Job → Val
  | .pump q => q
  | .inc q x => pair q x
  | .wrap x j => indirect x (arg j)

/-- What a job owns: the handle of its queue; and the cell of a counter, or the cell of an
adapter with what the inner job owns. -/
def cap : Job → Logic
  | .pump q => iprop(□ isQueue q)
  | .inc q x => iprop(□ isQueue q ∗ ∃ n : Int, x ↦ hl_val(#n))
  | .wrap x j => iprop(x ↦ func j ∗ cap j)

/-- The tasks: `f a` is the call of a job, with what the job owns. -/
abbrev isTask (f a : Val) : Logic := iprop(∃ j : Job, ⌜f = func j ∧ a = arg j⌝ ∗ cap j)

/-- The body of the invariant of the mailbox `l`: empty, or holding a task. -/
abbrev body (l : Loc) : Logic :=
  iprop((l ↦ hl_val(injl(#()))) ∨ ∃ f a : Val, l ↦ hl_val(injr((&f,&a))) ∗ isTask f a)

/-- The meaning of the labels: the label of the mailbox `l` at rank `0` is its body; a label of
a higher rank means `False`. -/
def slotDec : (s : Nat) → LabelAt (HeapBase Unit) SlotGF SlotU s → Logic
  | 0, .slot l => body l
  | _+1, _ => iprop(False)

theorem fits_isQueue (q : Val) : Fits 1 (isQueue q) :=
  Fits.exists fun _ => (fits_pure 1 _).sep HasRank.fits

theorem fits_cap (j : Job) : Fits 1 (cap j) := by
  induction j with
  | pump q => exact (fits_isQueue q).intuitionistically
  | inc q x =>
    exact (fits_isQueue q).intuitionistically.sep (Fits.exists fun _ => fits_pointsTo 1 _ _)
  | wrap x j ih => exact (fits_pointsTo 1 _ _).sep ih

theorem fits_isTask (f a : Val) : Fits 1 (isTask f a) :=
  Fits.exists fun j => (fits_pure 1 _).sep (fits_cap j)

/-- The meaning of the labels is stratified: the body of a mailbox fits at rank `1`. -/
instance stratified : Stratified slotDec where
  fits s u := by
    cases s with
    | zero =>
      cases u with
      | slot l => exact (fits_pointsTo 1 _ _).or (Fits.exists fun f => Fits.exists fun a =>
          (fits_pointsTo 1 _ _).sep (fits_isTask f a))
    | succ _ => exact fits_false _

/-- The program logic of the mailbox: the plain weakest precondition over the names below `1`, at
the decoder of `slotDec`, with the empty interface. -/
abbrev closedWp : Wp Logic := plainWp domain (dec slotDec) ∅

theorem access (l : Loc) :
    ownSlot l ⊢ fupd domain (dec slotDec) domain (NSet.diff domain ns)
      iprop(body l ∗ (body l -∗ fupd domain (dec slotDec) (NSet.diff domain ns) domain emp)) :=
  invAt_acc (D := slotDec) (SlotU.slot l) sub sub

theorem allocate (l : Loc) : body l ⊢ fupd domain (dec slotDec) domain domain (ownSlot l) :=
  (wand_intro sep_elim_left).trans
    (invAt_alloc (D := slotDec) (SlotU.slot l) NSet.infinite_univ sub)

theorem pump : Pump isQueue isTask run where
  ready q := by
    iintro Hq
    iexists Job.pump q
    isplitr
    · ipureintro; exact ⟨rfl,rfl⟩
    · rw [cap]; iexact Hq

theorem counter : Counter isQueue isTask put where
  ready q x := by
    iintro Hx
    iexists Job.inc q x
    isplitr
    · ipureintro; exact ⟨rfl,rfl⟩
    · rw [cap]; iexact Hx

/-- The adapter makes a task: the job `wrap x j`, around the job `j` of the task that it
wraps. -/
theorem adapter : Adapter isTask where
  wrap x f a := by
    iintro ⟨Hx, %j, %h, Hj⟩
    rcases h with ⟨rfl,rfl⟩
    iexists Job.wrap x j
    isplitr
    · ipureintro; exact ⟨rfl,rfl⟩
    · rw [cap]; iframe

theorem start : Start closedWp isQueue init where
  start Φ := by
    unfold closedWp plainWp
    iintro Hpost
    hl_rec
    hl_pures
    hl_bind
    iapply gwp_alloc
    iintro %l Hl
    imod allocate l $$ [Hl] with #Hi
    · ileft; iexact Hl
    hl_pures
    hl_value
    iapply Hpost
    imodintro
    iexists l
    isplitr
    · ipureintro; rfl
    · iexact Hi

theorem send : Send closedWp isQueue isTask put where
  send q f a Φ := by
    unfold closedWp plainWp
    iintro ⟨#Hq,Ht,HΦ⟩
    icases Hq with ⟨%l,%h,#Hi⟩
    subst q
    hl_rec
    hl_pures
    imod access l $$ Hi with ⟨(Hl|⟨%f',%a',Hl,-⟩),Hclose⟩
    all_goals
      iapply gwp_store $$ Hl
      iintro Hl
      imod Hclose $$ [Hl Ht]
      · iright; iexists f,a; iframe
      imodintro
      iexact HΦ

end Modules.Mailbox
end NoStepIndex

end
