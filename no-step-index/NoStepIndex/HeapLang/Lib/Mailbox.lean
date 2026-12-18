module

public import NoStepIndex.HeapLang.Lib.TaskQueue

/-! # A mailbox, with a node of its own

A mailbox is a cell that holds one message or none: `send q m` writes the message `m` into the
mailbox `q`, dropping a message that waits there, and `take q` empties the mailbox and returns
what it held, `injl #()` for none and `injr m` for a message `m`. Iris-Lean has no such library.

The messages are a family of codes, `Φ : Val → S.Code`, so that a message may be a stored
program. The body of the invariant of the mailbox `l` is a node of the library's own in the
syntax of the formulas (`mailboxes`): its operation is the location `l`, with a child at every
value `m`, the code of the message `m`, and its algebra reads it as "`l` holds no message, or a
message `m` with what the child at `m` means" (`mailboxAlgebra`). A user extends the syntax as
they extend the ghost state: the library asks the node by membership, `[FragmentIn mailboxes
S.nodes]`, with its algebra installed, `[Mailboxes S.level]`, and declares the algebra
(`mailboxes_algebraFor`), so that the signature of a user who names the node,
`heapSig (extNodes := .single mailboxes)`, has both. The code of the body is the node
(`mailboxInv`), whose meaning is declared once (`mailboxInv_means`), so `iinv` gives it in the
words of a user; the handle `isMailbox Φ q` is its invariant, `inv mailboxN (mailboxInv Φ l)`.
The same body is also a code of the notation,
`code(l ↦ injl #() ∨ ∃ m : Val, l ↦ injr m ∗ Φ m)`, of the same meaning: the node is not needed
by the mailbox, it is the example of a library that extends the syntax. A node whose algebra
mentions its own formula, which no code writes, is tested in `Examples/Sig/Mailbox.lean`.

The specifications are triples at the knowledge `G` at which they take and give what `Φ m`
means. With the tasks as messages (`TaskQueue.taskCode`), the mailbox is a task queue that keeps
one waiting task (`instTaskQueue`).

## Main statements
`mailboxes`, `mailboxAlgebra`, `mailboxInv_means`, `newMailbox_spec`, `send_spec`, `take_spec`,
`instTaskQueue` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.Mailbox
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Loc Val)
open HeapLangNotation
open Ordinals (Ordinal)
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

/-! ## The node -/

/-- The fragment of the mailboxes: an operation is a location, with a child at every value, the
message that the mailbox may hold. -/
abbrev mailboxes : Fragment.{1} := ⟨ULift.{1} Loc, fun _ _ => ULift.{1} Val⟩

section Algebra
variable {S A : Signature.{1}} {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] {r : Ordinal.{0}}

variable (S A B GF r) in
/-- The algebra of the mailboxes at the rank `r`: the node of `l` reads as "`l` holds no message,
or a message `m` with what the child at `m` means". -/
def mailboxAlgebra : Algebra S A B GF r mailboxes where
  eval o _ vs := iprop(o.down ↦ hl_val(injl(#())) ∨ ∃ m : Val, o.down ↦ hl_val(injr(&m)) ∗ vs ⟨m⟩)
  fits _ _ _ h := (fits_pointsTo _ _ _).or (Fits.exists fun m => (fits_pointsTo _ _ _).sep (h ⟨m⟩))

/-- The library declares the algebra of its fragment, so that a signature with the fragment finds
it (`heapSig`). -/
instance mailboxes_algebraFor : AlgebraFor mailboxes S A B GF r (mailboxAlgebra S A B GF r) :=
  ⟨⟩

/-- The mailboxes are installed at the level `L`: a reducible name of the installation of their
algebra. -/
abbrev Mailboxes [FragmentIn mailboxes S] (L : Level S A B GF r) : Prop :=
  AlgebraIn L (mailboxAlgebra S A B GF r)

end Algebra

/-! ## The invariant -/

section Predicates
variable {S : Sig} [FragmentIn mailboxes S.nodes] [Mailboxes S.level]

/-- The body of the invariant of the mailbox `l` whose messages satisfy `Φ`: its node, over the
codes of the messages. -/
abbrev mailboxInv (Φ : Val → S.Code) (l : Loc) : S.Code :=
  Code.node (mailboxAlgebra S.nodes S.asks S.Base S.GF S.rank) ⟨l⟩ fun m => Φ m.down

/-- The body of the invariant of a mailbox means "`l` holds no message, or a message `m` with what
its code means". -/
instance mailboxInv_means (Φ : Val → S.Code) {P : Val → S.Know → S.iProp}
    [hP : ∀ m, (Φ m).Means (P m)] (l : Loc) :
    (mailboxInv Φ l).Means fun G =>
      iprop(l ↦ hl_val(injl(#())) ∨ ∃ m : Val, l ↦ hl_val(injr(&m)) ∗ P m G) :=
  ⟨funext fun G => by simp only [fun m => (hP m).pred_eq]; rfl⟩

/-- The value `q` is a mailbox whose messages satisfy `Φ`: a location with the invariant of its
body. -/
def isMailbox (Φ : Val → S.Code) (q : Val) : S.iProp :=
  iprop(∃ l : Loc, ⌜q = hl_val(#l)⌝ ∗ inv mailboxN (mailboxInv Φ l))

/-- The handle is persistent. -/
instance isMailbox_persistent (Φ : Val → S.Code) (q : Val) : Persistent (isMailbox Φ q) := by
  unfold isMailbox; infer_instance

end Predicates

/-! ## The specifications -/

section Specs
variable {S : Sig} [FragmentIn mailboxes S.nodes] [Mailboxes S.level] {G : S.Know}

/-- Making a mailbox gives its handle, for every family of codes of its messages. -/
theorem newMailbox_spec (Φ : Val → S.Code) :
    {{ True }} hl(v(&newMailbox) #()) {{ q, RET q; isMailbox Φ q }} := by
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
    {{ isMailbox Φ q ∗ P m G }} hl(v(&send) v(&q) v(&m)) @ G ; ⊤ {{ RET hl_val(#()); True }} := by
  wp_start
  unfold isMailbox
  iintro %Ψ ⟨⟨%l, %hq, #Hinv⟩, Hm⟩ HΨ
  subst hq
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
    {{ isMailbox Φ q }} hl(v(&take) v(&q)) @ G ; ⊤
    {{ v, RET v; ⌜v = hl_val(injl(#()))⌝ ∨ ∃ m : Val, ⌜v = hl_val(injr(&m))⌝ ∗ P m G }} := by
  wp_start
  unfold isMailbox
  iintro %Ψ ⟨%l, %hq, #Hinv⟩ HΨ
  subst hq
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

variable {S : Sig} [FragmentIn mailboxes S.nodes] [Mailboxes S.level] {G : S.Know}

/-- Putting a task takes its claim. -/
theorem put_spec (q f a : Val) :
    {{ isMailbox taskCode q ∗ known[G](task f a) }} hl(v(&send) v(&q) v((&f, &a))) @ G ; ⊤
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
    {{ isMailbox taskCode q }} hl(v(&take) v(&q)) @ G ; ⊤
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
  newQueue_spec := newMailbox_spec taskCode
  put_spec := put_spec
  take_spec := take_task_spec

end TaskQueue

end HeapLang.Mailbox
end NoStepIndex

end
