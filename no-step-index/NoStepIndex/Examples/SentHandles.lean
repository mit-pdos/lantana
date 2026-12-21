module

public import NoStepIndex.Examples.TwoLocks
public import NoStepIndex.HeapLang.Lib.LockedQueue
public import NoStepIndex.HeapLang.Lib.Mailbox
public import NoStepIndex.HeapLang.Lib.Spawn

/-! # Handles sent through a library

A library's handle is a message of another library, by its code (`HasCode`). A thread sends a lock
with its cell through a queue on a lock and keeps using it, as its handle is persistent
(`sendLock_adequate` at the spin lock, `sendLock_ticket_adequate` at the ticket lock); a thread
sends the join handle of a spawned computation through a mailbox, which moves it, as it owns a
token (`sendJoin_adequate`). Iris's proofs of the clients are these, with no later: here a handle,
which holds an invariant, is a message by its code. -/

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
    wp_smart_apply LockedQueue.push_spec $$ [$Hq] with -
    · iexists γ, lk, d
      iframe Hlk
      ipureintro; rfl
    wp_smart_apply L.acquire_spec $$ Hlk with ⟨Hγ, %n, Hd, %_⟩
    wp_store
    wp_smart_apply L.release_spec $$ [$Hlk $Hγ Hd] with -
    · iexists 1
      iframe Hd
      ipureintro; exact Or.inr rfl
    itrivial
  · -- The receiver: pop the queue, and read the cell it gets under the lock it gets.
    wp_smart_apply LockedQueue.pop_spec $$ Hq with %v (%rfl | ⟨%t, %rfl, %γ, %lk, %d, %rfl, #Hlk⟩)
    · wp_pures
      iapply HΦ
      ipureintro; exact Or.inl rfl
    wp_smart_apply L.acquire_spec $$ Hlk with ⟨Hγ, %n, Hd, %hn⟩
    wp_load
    wp_smart_apply L.release_spec $$ [$Hlk $Hγ Hd] with -
    · iexists n
      iframe Hd %hn
    wp_pures
    iapply HΦ
    ipureintro
    rcases hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem sendLock_adequate (σ : State) :
    Adequate (sendLock lockSig) σ (fun v => v = hl_val(#0) ∨ v = hl_val(#1)) :=
  Sig.triple_adequacy sendLock_spec σ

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

theorem sendJoin_spec [Component (GenMap TokenR) S.Base] :
    {{ emp }} sendJoin {{ v, RET v; ⌜v = hl_val(#0) ∨ v = hl_val(#42)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold sendJoin
  wp_apply Mailbox.newMailbox_spec joinCode with %mb #Hmb
  wp_pures
  wp_fork
  · -- The sender: spawn the thread, send its join handle.
    wp_smart_apply Spawn.spawn_spec spawnN (fun v => code(⌜v = hl_val(#42)⌝)) with %l Hl
    · wp_rec
      wp_pures
      ipureintro; rfl
    wp_smart_apply Mailbox.send_spec $$ [$Hmb Hl] with -
    · iexists l
      iframe Hl
      ipureintro; rfl
    itrivial
  · -- The receiver: take the join handle, join the thread.
    wp_smart_apply Mailbox.take_spec $$ Hmb with %v (%rfl | ⟨%m, %rfl, %l, %rfl, Hl⟩)
    · wp_pures
      iapply HΦ
      ipureintro; exact Or.inl rfl
    wp_smart_apply Spawn.join_spec $$ Hl with %v %rfl
    iapply HΦ
    ipureintro; exact Or.inr rfl

theorem sendJoin_adequate (σ : State) :
    Adequate sendJoin σ (fun v => v = hl_val(#0) ∨ v = hl_val(#42)) :=
  Sig.triple_adequacy (sendJoin_spec (S := lockSig)) σ

end Examples.SentHandles
end NoStepIndex

end
