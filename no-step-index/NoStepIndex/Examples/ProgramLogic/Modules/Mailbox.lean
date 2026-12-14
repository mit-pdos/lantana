import NoStepIndex.Examples.ProgramLogic.Modules.Contracts
import NoStepIndex.HeapLang.Adequacy
import NoStepIndex.Model.Tokens.RegCam
import NoStepIndex.Model.InvTower.Invariants

/-! # The mailbox: a second backend

A second implementation of the contracts of the queue
(`NoStepIndex/Examples/ProgramLogic/Modules/Contracts.lean`), written apart from the queue by
knowledge: one mailbox cell per queue, in which `put` writes a task (the last writer wins) and from
which `run` takes the waiting task, if there is one, and calls it. This file gives `Start`, `Send`
and the three providers; `NoStepIndex/Examples/ProgramLogic/Modules/MailboxRun.lean` gives `Poll`
and `Call`; `NoStepIndex/Examples/ProgramLogic/Modules/MailboxLink.lean` links the same proofs of
the facade and of the application as the queue by knowledge
(`NoStepIndex/Examples/ProgramLogic/Modules/QueueLink.lean`).

**The tasks are a closed grammar.** A job (`Job`) is a pump on a queue, a counter on a queue and a
cell, or an adapter around another job, with any number of adapters. A job determines a function
(`func`), an argument (`arg`), and what it owns (`cap`). A task is the ownership of a job of the
call, `isTask f a = ∃ j, ⌜f = func j ∧ a = arg j⌝ ∗ cap j`: the three providers are tasks by
definition (`pump`, `counter`, `adapter`), and no other callback is
(`NoStepIndex/Examples/ProgramLogic/Modules/MailboxLimit.lean`).

**The world.** The tower at the ranks `Nat`, over the base of the heap, with the ghost state of
invariants whose names are mailboxes (`SlotGF`). The handle of a queue `#l` (`isQueue`) is the
invariant of the name `l` of rank `0` (`ownSlot l`), whose body is `l ↦ injl #()`, an empty
mailbox, or `l ↦ injr (f, a) ∗ isTask f a`, a waiting task (`body l`). The body holds resources
only: no weakest precondition and no knowledge. It fits at rank `1` (`fits_isTask`), so the
decoder is stratified (`slotDec`), and the program logic is the plain weakest precondition over
the cut at `1`, at the decoder of the bodies, with the empty interface (`closedWp`). The backend
uses ranks; it uses no knowledge.

| Statement | Here |
|---|---|
| the handle, what a job owns, a task fit at rank `1` | `fits_isQueue`, `fits_cap`, `fits_isTask` |
| the decoder of the bodies is stratified | `stratified` |
| open the invariant of a mailbox | `access` |
| allocate it | `allocate` |
| the three providers make tasks | `pump`, `counter`, `adapter` |
| `init #()` allocates a mailbox and its invariant | `start` |
| `put` writes the task into the mailbox | `send` |

`put` drops a task that is still waiting: the contracts are of safety, and say nothing of
delivery. -/

noncomputable section

namespace NoStepIndex
namespace Modules.Mailbox
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-- Create a queue: allocate an empty mailbox. -/
def init : Val := hl_val(λ _, let l := ref(injl(#())); l)

/-- Put a task into a queue: write it into the mailbox. -/
def put : Val := hl_val(λ q t, q ← injr(t))

/-- Run a queue: empty the mailbox, and call the task that was waiting there, if any. -/
def run : Val := hl_val(λ q, match xchg(q, injl(#())) with
  | injl(_) => #()
  | injr(t) => (fst(t)) (snd(t)))

/-- The signature of the names: a mailbox, at every rank. -/
inductive SlotU (_ : Type) where
  /-- The name of the mailbox `l`. -/
  | slot (l : Loc)

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base := HeapCam Loc (Option Val) × Unit

/-- The ghost state: invariants whose names are mailboxes. -/
abbrev SlotGF : Type → Type := Over SlotU RegF

/-- The propositions: the tower at the ranks `Nat`, over `Base`, with the ghost state
`SlotGF`. -/
abbrev Logic := IProp Nat Base SlotGF

/-- The domain of the program logic: the names of rank `0`. -/
abbrev domain : NSet (IName Nat) := cut 1

/-- The namespace of the mailboxes: every name of rank `0`. -/
abbrev ns : NSet (IName Nat) := nspace 0 NSet.univ

/-- The namespace is in the domain. -/
theorem sub : NSet.Subset ns domain := nspace_subset_cut (Rank.lt_succ 0)

/-- The invariant of the mailbox `l`. -/
abbrev ownSlot (l : Loc) : Logic := invU NSet.univ 0 (SlotU.slot l)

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

/-- The meaning of the names: the name `l` of rank `0` is the body of the mailbox `l`; there is
no name of a higher rank. -/
def slotDec : (s : Nat) → SlotU (Carrier Base SlotGF s) → Logic
  | 0, .slot l => body l
  | _+1, _ => iprop(False)

/-- The handle fits at rank `1`. -/
theorem fits_isQueue (q : Val) : Fits 1 (isQueue q) :=
  Fits.exists fun _ => (fits_pure 1 _).sep HasRank.fits

/-- What a job owns fits at rank `1`. -/
theorem fits_cap (j : Job) : Fits 1 (cap j) := by
  induction j with
  | pump q => exact (fits_isQueue q).intuitionistically
  | inc q x =>
    exact (fits_isQueue q).intuitionistically.sep (Fits.exists fun _ => fits_pointsTo 1 _ _)
  | wrap x j ih => exact (fits_pointsTo 1 _ _).sep ih

/-- A task fits at rank `1`. -/
theorem fits_isTask (f a : Val) : Fits 1 (isTask f a) :=
  Fits.exists fun j => (fits_pure 1 _).sep (fits_cap j)

/-- The meaning of the names is stratified: the body of a mailbox fits at rank `1`. -/
instance stratified : Stratified slotDec where
  fits s u := by
    cases s with
    | zero =>
      cases u with
      | slot l => exact (fits_pointsTo 1 _ _).or (Fits.exists fun f => Fits.exists fun a =>
          (fits_pointsTo 1 _ _).sep (fits_isTask f a))
    | succ _ => exact fits_false _

/-- The program logic of the mailbox: the plain weakest precondition over the cut at `1`, at the
decoder of `slotDec`, with the empty interface. -/
abbrev closedWp : Wp Logic := plainWp domain (dec slotDec) ∅

/-- Open the invariant of the mailbox `l`. -/
theorem access (l : Loc) :
    ownSlot l ⊢ fupd domain (dec slotDec) domain (NSet.diff domain ns)
      iprop(body l ∗ (body l -∗ fupd domain (dec slotDec) (NSet.diff domain ns) domain emp)) :=
  invU_acc (D := slotDec) (SlotU.slot l) sub sub

/-- Allocate the invariant of the mailbox `l` from its body. -/
theorem allocate (l : Loc) : body l ⊢ fupd domain (dec slotDec) domain domain (ownSlot l) :=
  invU_alloc (D := slotDec) (SlotU.slot l) NSet.infinite_univ sub

/-- **The pump is a task**: the job `pump q`. -/
theorem pump : Pump isQueue isTask run where
  ready q := by
    iintro Hq
    iexists Job.pump q
    isplitr
    · ipureintro; exact ⟨rfl,rfl⟩
    · rw [cap]; iexact Hq

/-- **The counter is a task**: the job `inc q x`. -/
theorem counter : Counter isQueue isTask put where
  ready q x := by
    iintro Hx
    iexists Job.inc q x
    isplitr
    · ipureintro; exact ⟨rfl,rfl⟩
    · rw [cap]; iexact Hx

/-- **The adapter makes a task**: the job `wrap x j`, around the job `j` of the task that it
wraps. -/
theorem adapter : Adapter isTask where
  wrap x f a := by
    iintro ⟨Hx, %j, %h, Hj⟩
    rcases h with ⟨rfl,rfl⟩
    iexists Job.wrap x j
    isplitr
    · ipureintro; exact ⟨rfl,rfl⟩
    · rw [cap]; iframe

/-- **Creating a queue**: allocate an empty mailbox, and its invariant. -/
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

/-- **Putting a task**: open the invariant, write the task over what the mailbox holds, and
close the invariant with the task. -/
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
