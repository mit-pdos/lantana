module

public import NoStepIndex.Examples.TwoLocks
public import NoStepIndex.HeapLang.Lib.LockedQueue
public import NoStepIndex.HeapLang.Lib.Mailbox
public import NoStepIndex.HeapLang.Lib.Spawn

/-! # Handles sent through a library

A library's handle is a message of another library: the code of a message holds the handle under
its name (`HasCode`), and the receiver gets the handle back from the library's specification.

- A lock through a queue (`sendLock`): a thread makes a cell at `0` and a lock that protects it
  (the cell holds `0` or `1`), pushes the pair into a queue on a lock of the same interface,
  then stores `1` into the cell under its lock; the main thread pops the queue and, if it gets
  the pair, reads the cell under the lock it got. It returns `0` or `1` (`sendLock_spec`), from
  every state, at the spin lock and at the ticket lock (`sendLock_adequate`,
  `sendLock_ticket_adequate`). Three invariants are nested: the queue's lock's, which stores
  the elements, each of which stores the handle of a lock (`lockedCell`), whose invariant stores
  the cell. The lock's handle is persistent: the sender keeps it and uses it after sending it.
- A thread through a mailbox (`sendJoin`): a thread spawns a computation of `6 * 7` and sends
  its join handle through a mailbox; the main thread takes it and joins the computation. It
  returns `0` or `42` (`sendJoin_spec`, `sendJoin_adequate`). The join handle owns a token: it
  is not persistent, and the mailbox moves it from the sender to the receiver.

Iris writes the same messages, `∃ γ lk d, ⌜v = (lk, #d)⌝ ∗ is_lock γ lk (…)` and
`∃ l, ⌜m = #l⌝ ∗ join_handle l Ψ`, in invariants of any proposition; the queue's `acquire` and the
mailbox's exchange give them with no later (stripped in the proofs of the libraries by the step
that opens their invariants), and its proofs of the clients are these, with no `▷`, `iNext` or
Löb induction. Here a handle, which holds an invariant, has the rank above the signature's and no
native code: it is a message by its code, and the proofs are the same.

## Main statements
`sendLock_spec`, `sendLock_adequate`, `sendLock_ticket_adequate`, `sendJoin_spec`,
`sendJoin_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.SentHandles
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig
open HeapLang
open LockClient (lockSig)
open TwoLocks (ticketSig)

variable {S : Sig}

/-! ## A lock through a queue -/

/-- A thread makes a cell and a lock, pushes them into a queue, and stores `1` into the cell
under the lock; the main thread pops the queue and reads the cell it gets under its lock. -/
def sendLock (S : Sig) [L : Lock S] : Exp := hl(
  let q := &(LockedQueue.newQueue S) #();
  fork(let d := ref(#0); let lk := &L.newlock #(); &(LockedQueue.push S) q (lk, d);
    &L.acquire lk; d ← #1; &L.release lk);
  match &(LockedQueue.pop S) q with
  | injl(_) => #0
  | injr(p) => &L.acquire (fst(p)); let n := !(snd(p)); &L.release (fst(p)); n)

/-- The resource of a sent lock: the cell `d` holds `0` or `1`. -/
abbrev bitCode (d : Loc) : S.Code :=
  code(∃ n : Int, d ↦ hl_val(#n) ∗ ⌜n = 0 ∨ n = 1⌝)

/-- An element of the queue: a lock and its cell, with the lock's handle. -/
abbrev lockedCell [L : Lock S] (v : Val) : S.Code :=
  code(∃ (γ : L.name) (lk : Val) (d : Loc), ⌜v = hl_val((&lk, #d))⌝ ∗ L.isLock γ lk (bitCode d))

/-- The client returns `0` or `1`, at every knowledge: the queue gives the lock's handle. -/
theorem sendLock_spec [L : Lock S] :
    {{ emp }} (sendLock S) {{ v, RET v; ⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold sendLock
  wp_apply LockedQueue.newQueue_spec lockedCell with %q #Hq
  wp_pures
  wp_fork
  · -- The sender: make the cell and its lock, send them, then store `1` under the lock.
    wp_alloc d with Hd
    wp_smart_apply L.newlock_spec (bitCode d) $$ [Hd] with %lk %γ #Hlk
    · iexists 0
      iframe Hd
      ipureintro; exact Or.inl rfl
    wp_smart_apply LockedQueue.push_spec lockedCell q hl_val((&lk, #d)) $$ [Hq Hlk] with -
    · iframe Hq
      iexists γ, lk, d
      iframe Hlk
      ipureintro; rfl
    wp_smart_apply L.acquire_spec $$ Hlk with ⟨Hγ, %n, Hd, %_⟩
    wp_store
    wp_smart_apply L.release_spec γ lk (bitCode d) $$ [Hγ Hd] with -
    · iframe Hlk Hγ
      iexists 1
      iframe Hd
      ipureintro; exact Or.inr rfl
    itrivial
  · -- The receiver: pop the queue, and read the cell it gets under the lock it gets.
    wp_smart_apply LockedQueue.pop_spec lockedCell q $$ Hq
      with %v (%rfl | ⟨%t, %rfl, %γ, %lk, %d, %rfl, #Hlk⟩)
    · wp_pures
      iapply HΦ
      ipureintro; exact Or.inl rfl
    wp_pures
    wp_apply L.acquire_spec $$ Hlk with ⟨Hγ, %n, Hd, %hn⟩
    wp_pures
    wp_load
    wp_smart_apply L.release_spec γ lk (bitCode d) $$ [Hγ Hd] with -
    · iframe Hlk Hγ
      iexists n
      iframe Hd %hn
    wp_pures
    iapply HΦ
    ipureintro
    rcases hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- With the spin lock, the client is safe from every state and returns `0` or `1`. -/
theorem sendLock_adequate (σ : State) :
    Adequate (sendLock lockSig) σ (fun v => v = hl_val(#0) ∨ v = hl_val(#1)) :=
  Sig.triple_adequacy sendLock_spec σ

/-- With the ticket lock, the client is safe from every state and returns `0` or `1`. -/
theorem sendLock_ticket_adequate (σ : State) :
    Adequate (sendLock ticketSig) σ (fun v => v = hl_val(#0) ∨ v = hl_val(#1)) :=
  Sig.triple_adequacy sendLock_spec σ

/-! ## A thread through a mailbox -/

/-- The computation of the spawned thread. -/
def answer : Val := hl_val(λ _, #6 * #7)

/-- A thread spawns `answer` and sends its join handle through a mailbox; the main thread takes
the handle and joins the thread. -/
def sendJoin : Exp := hl(
  let mb := &Mailbox.newMailbox #();
  fork(let h := &Spawn.spawn &answer; &Mailbox.send mb h);
  match &Mailbox.take mb with
  | injl(_) => #0
  | injr(h) => &Spawn.join h)

/-- The namespace of the invariants of the spawned threads. -/
abbrev spawnN : Namespace := nroot.@"spawn"

/-- A message of the mailbox: the join handle of a thread that returns `42`. -/
abbrev joinCode [Component (GenMap TokenR) S.Base] (m : Val) : S.Code :=
  code(∃ l : Loc, ⌜m = hl_val(#l)⌝ ∗ Spawn.joinHandle spawnN l fun v => code(⌜v = hl_val(#42)⌝))

/-- The client returns `0` or `42`, at every knowledge: the mailbox moves the join handle. -/
theorem sendJoin_spec [Component (GenMap TokenR) S.Base] :
    {{ emp }} sendJoin {{ v, RET v; ⌜v = hl_val(#0) ∨ v = hl_val(#42)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold sendJoin
  wp_apply Mailbox.newMailbox_spec joinCode with %mb #Hmb
  wp_pures
  wp_fork
  · -- The sender: spawn the thread, send its join handle.
    wp_smart_apply Spawn.spawn_spec spawnN (fun v => code(⌜v = hl_val(#42)⌝)) answer
      with %l Hl
    · unfold answer
      wp_pures
      ipureintro; rfl
    wp_smart_apply Mailbox.send_spec joinCode mb hl_val(#l) $$ [Hl] with -
    · iframe Hmb
      iexists l
      iframe Hl
      ipureintro; rfl
    itrivial
  · -- The receiver: take the join handle, join the thread.
    wp_smart_apply Mailbox.take_spec joinCode mb $$ Hmb
      with %v (%rfl | ⟨%m, %rfl, %l, %rfl, Hl⟩)
    · wp_pures
      iapply HΦ
      ipureintro; exact Or.inl rfl
    wp_pures
    wp_apply Spawn.join_spec spawnN (fun v => code(⌜v = hl_val(#42)⌝)) l $$ Hl with %v %rfl
    iapply HΦ
    ipureintro; exact Or.inr rfl

/-- The client is safe from every state and returns `0` or `42`. -/
theorem sendJoin_adequate (σ : State) :
    Adequate sendJoin σ (fun v => v = hl_val(#0) ∨ v = hl_val(#42)) :=
  Sig.triple_adequacy (sendJoin_spec (S := lockSig)) σ

end Examples.SentHandles
end NoStepIndex

end
