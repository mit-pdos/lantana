module

public import NoStepIndex.HeapLang.Lib.TaskQueue

/-! # A mailbox

A mailbox is a cell that holds one message or none: `send q m` writes the message `m` into the
mailbox `q`, dropping a message that waits there, and `take q` empties the mailbox and returns
what it held, `injl #()` for none and `injr m` for a message `m`. Iris-Lean has no such library.

The messages are a family of codes, `Φ : Val → S.Code`, so that a message may be a stored
program. The body of the invariant of the mailbox `l` is the code written as the proposition it
means, `mailboxInv Φ l := code(l ↦ injl #() ∨ ∃ m, l ↦ injr m ∗ Φ m)`, an abbreviation, so that
what it means is found from what the codes of the messages mean; the handle `isMailbox Φ q` is
its invariant, `inv mailboxN (mailboxInv Φ l)`, for the cell of `q`, and has a code found from its
definition (`isMailbox_hasCode`), so that a code stores it: a message may be a handle, of a lock, a
thread or a mailbox of other messages (`Examples/SentHandles.lean`). A mailbox whose messages are
mailboxes of the same kind is a predicate that mentions its own invariant, which Iris writes as a
guarded fixpoint and no code writes: it is the case study `Examples/RecursiveMailbox.lean`, with a
node of the syntax of its own.

The specifications are triples at the knowledge `G` at which they take and give what `Φ m`
means. With the tasks as messages (`TaskQueue.taskCode`), the mailbox is a task queue that keeps
one waiting task (`instTaskQueue`).

## Main statements
`newMailbox_spec`, `send_spec`, `take_spec`, `instTaskQueue` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.Mailbox
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Loc Val)
open HeapLangNotation
open Formula
open scoped Sig

/-- Make an empty mailbox. -/
def newMailbox : Val := hl_val(λ _, ref(injl(#())))

/-- Write the message `m` into the mailbox `q`. -/
def send : Val := hl_val(λ q m, q ← injr(m))

/-- Empty the mailbox `q`, and return what it held. -/
def take : Val := hl_val(λ q, xchg(q, injl(#())))

/-- The namespace of the invariants of the mailboxes. -/
abbrev mailboxN : Namespace := nroot.@"mailbox"

/-! ## The invariant -/

section Predicates
variable {S : Sig}

/-- The body of the invariant of the mailbox `l` whose messages satisfy `Φ`: the cell holds no
message, or a message `m` with what its code means. -/
abbrev mailboxInv (Φ : Val → S.Code) (l : Loc) : S.Code :=
  code(l ↦ hl_val(injl(#())) ∨ ∃ m : Val, l ↦ hl_val(injr(&m)) ∗ Φ m)

/-- The value `q` is a mailbox whose messages satisfy `Φ`: a location with the invariant of its
body. -/
def isMailbox (Φ : Val → S.Code) (q : Val) : S.iProp :=
  iprop(∃ l : Loc, ⌜q = hl_val(#l)⌝ ∗ inv mailboxN (mailboxInv Φ l))

/-- The handle is persistent. -/
instance isMailbox_persistent (Φ : Val → S.Code) (q : Val) : Persistent (isMailbox Φ q) := by
  unfold isMailbox; infer_instance

/-- The handle has a code, found from its definition: a code stores it under its name. -/
instance isMailbox_hasCode (Φ : Val → S.Code) (q : Val) : HasCode S.level (isMailbox Φ q) := by
  unfold isMailbox; infer_instance

end Predicates

/-! ## The specifications -/

section Specs
variable {S : Sig} {G : S.Know}

/-- Making a mailbox gives its handle, for every family of codes of its messages. -/
theorem newMailbox_spec (Φ : Val → S.Code) :
    {{ True }} hl(&newMailbox #()) {{ q, RET q; isMailbox Φ q }} := by
  wp_start
  iintro %Ψ - HΨ
  wp_rec
  wp_alloc l with Hl
  imod Sig.inv_alloc mailboxN (mailboxInv Φ l) $$ [Hl] with #Hinv
  · ileft; iexact Hl
  iapply HΨ
  unfold isMailbox
  iexists l
  iframe Hinv
  ipureintro; rfl

/-- Sending a message takes what its code means; a message that waits is dropped. -/
theorem send_spec (Φ : Val → S.Code) {P : Val → S.Know → S.iProp} [∀ m, (Φ m).Means (P m)]
    (q m : Val) :
    {{ isMailbox Φ q ∗ P m G }} hl(&send &q &m) @ G ; ⊤ {{ RET hl_val(#()); True }} := by
  wp_start
  unfold isMailbox
  iintro %Ψ ⟨⟨%l, %rfl, #Hinv⟩, Hm⟩ HΨ
  wp_rec
  wp_pures
  iinv Hinv with (Hl | ⟨%m', Hl, -⟩) Hclose
  all_goals
    wp_store
    imod Hclose $$ [Hl Hm]
    · iright; iexists m; iframe Hl Hm
    imodintro
    iapply HΨ
    itrivial

/-- Taking from a mailbox gives none, or a message with what its code means. -/
theorem take_spec (Φ : Val → S.Code) {P : Val → S.Know → S.iProp} [∀ m, (Φ m).Means (P m)]
    (q : Val) :
    {{ isMailbox Φ q }} hl(&take &q) @ G ; ⊤
    {{ v, RET v; ⌜v = hl_val(injl(#()))⌝ ∨ ∃ m : Val, ⌜v = hl_val(injr(&m))⌝ ∗ P m G }} := by
  wp_start
  unfold isMailbox
  iintro %Ψ ⟨%l, %rfl, #Hinv⟩ HΨ
  wp_rec
  wp_pures
  iinv Hinv with (Hl | ⟨%m, Hl, Hm⟩) Hclose
  · wp_xchg
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    iapply HΨ
    ileft; ipureintro; rfl
  · wp_xchg
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    iapply HΨ
    iright; iexists m
    iframe Hm
    ipureintro; rfl

end Specs

/-! ## As a task queue -/

section TaskQueue

open TaskQueue (task taskCode)

variable {S : Sig} {G : S.Know}

/-- Putting a task takes its claim. -/
theorem put_spec (q f a : Val) :
    {{ isMailbox taskCode q ∗ known[G](task f a) }} hl(&send &q v((&f, &a))) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Ψ ⟨#Hq, Ht⟩ HΨ
  wp_apply send_spec taskCode q hl_val((&f, &a)) $$ [Ht] with -
  · iframe Hq
    iexists f, a
    iframe Ht
    ipureintro; rfl
  iapply HΨ
  itrivial

/-- Taking a task gives none, or a task with its claim. -/
theorem take_task_spec (q : Val) :
    {{ isMailbox taskCode q }} hl(&take &q) @ G ; ⊤
    {{ v, RET v; ⌜v = hl_val(injl(#()))⌝ ∨
      ∃ f a : Val, ⌜v = hl_val(injr((&f, &a)))⌝ ∗ known[G](task f a) }} := by
  wp_start
  iintro %Ψ #Hq HΨ
  wp_apply take_spec taskCode q $$ Hq with %v (%hv | ⟨%m, %hv, %f, %a, %hm, Ht⟩)
  · iapply HΨ
    ileft
    ipureintro; exact hv
  · subst hm
    iapply HΨ
    iright
    iexists f, a
    iframe Ht
    ipureintro; exact hv

/-- The mailbox, with the tasks as messages, an instance of the interface of a task queue. -/
@[instance_reducible] def instTaskQueue : TaskQueue S where
  newQueue := newMailbox
  put := send
  take := take
  isQueue := isMailbox taskCode
  isQueue_persistent := isMailbox_persistent taskCode
  isQueue_hasCode := isMailbox_hasCode taskCode
  newQueue_spec := newMailbox_spec taskCode
  put_spec := put_spec
  take_spec := take_task_spec

end TaskQueue

end HeapLang.Mailbox
end NoStepIndex

end
