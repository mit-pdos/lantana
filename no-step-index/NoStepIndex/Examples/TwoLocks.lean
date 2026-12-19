module

public import NoStepIndex.Examples.LockClient
public import NoStepIndex.HeapLang.Lib.TicketLock

/-! # The interface of a lock at its two instances

The clients of `Examples/LockClient.lean`, written against the interface of a lock, are closed at
the ticket lock (`TicketLock.instLock`), at the standard signature with its ghost state
(`ticketSig`), and are adequate from every state, with no change to their proofs.

A client with two locks, `L₁ L₂ : Lock S`, each protecting a cell that holds `0` or `1`
(`twoLockClient_spec`), is closed at one signature with both implementations
(`twoLockSig`, whose base has the tokens and the ghost state of the ticket lock): the spin lock
for the first, the ticket lock for the second.

## Main statements
`counterClient_ticket_adequate`, `callbackClient_ticket_adequate`, `twoLockClient_spec`,
`twoLockClient_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.TwoLocks
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig
open HeapLang (Lock)
open LockClient (counterClient counterClient_spec callbackClient callbackClient_spec cellBody)

/-! ## The clients of one lock, closed at the ticket lock -/

/-- The standard signature with the ghost state of the ticket lock. -/
abbrev ticketSig : Sig := heapSig (ExtRes := GenMap HeapLang.TicketLock.TicketR)

/-- The lock of `ticketSig`: the ticket lock. -/
instance : Lock ticketSig := HeapLang.TicketLock.instLock

/-- The client with the ticket lock is safe from every state and returns `0` or `1`. -/
theorem counterClient_ticket_adequate (σ : State) :
    Adequate (counterClient ticketSig) σ (fun v => v = hl_val(#0) ∨ v = hl_val(#1)) :=
  Sig.triple_adequacy counterClient_spec σ

/-- The client of the callbacks with the ticket lock is safe from every state. -/
theorem callbackClient_ticket_adequate (σ : State) :
    Adequate (callbackClient ticketSig) σ (fun _ => True) :=
  Sig.triple_adequacy callbackClient_spec σ

/-! ## Two locks of two implementations -/

variable {S : Sig}

/-- Two cells, each protected by a lock of its own: a forked thread stores `1` into each, the
main thread reads both. -/
def twoLockClient (S : Sig) (L₁ L₂ : Lock S) : Exp := hl(
  let c₁ := ref(#0);
  let c₂ := ref(#0);
  let lk₁ := v(&L₁.newlock) #();
  let lk₂ := v(&L₂.newlock) #();
  fork(v(&L₁.acquire) lk₁; c₁ ← #1; v(&L₁.release) lk₁;
    v(&L₂.acquire) lk₂; c₂ ← #1; v(&L₂.release) lk₂);
  v(&L₁.acquire) lk₁;
  let n₁ := !c₁;
  v(&L₁.release) lk₁;
  v(&L₂.acquire) lk₂;
  let n₂ := !c₂;
  v(&L₂.release) lk₂;
  (n₁, n₂))

/-- The client returns a pair of `0`s and `1`s, at every knowledge. -/
theorem twoLockClient_spec (L₁ L₂ : Lock S) :
    {{ emp }} (twoLockClient S L₁ L₂)
    {{ v, RET v; ⌜∃ n₁ n₂ : Int, v = hl_val((#n₁, #n₂)) ∧ (n₁ = 0 ∨ n₁ = 1) ∧
      (n₂ = 0 ∨ n₂ = 1)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold twoLockClient
  wp_alloc c₁ with Hc₁
  wp_pures
  wp_alloc c₂ with Hc₂
  wp_pures
  wp_apply L₁.newlock_spec (cellBody c₁) $$ [Hc₁]
  · iexists 0
    iframe Hc₁
    ipureintro; exact Or.inl rfl
  iintro %lk₁ %γ₁ #Hlk₁
  wp_pures
  wp_apply L₂.newlock_spec (cellBody c₂) $$ [Hc₂]
  · iexists 0
    iframe Hc₂
    ipureintro; exact Or.inl rfl
  iintro %lk₂ %γ₂ #Hlk₂
  wp_pures
  wp_fork
  · -- The forked thread: store `1` into each cell, under its lock.
    wp_apply L₁.acquire_spec $$ Hlk₁ with ⟨Hγ, %n, Hc, %_⟩
    wp_pures
    wp_store
    wp_pures
    wp_apply L₁.release_spec γ₁ lk₁ (cellBody c₁) $$ [Hγ Hc]
    · iframe Hlk₁ Hγ
      iexists 1
      iframe Hc
      ipureintro; exact Or.inr rfl
    iintro -
    wp_pures
    wp_apply L₂.acquire_spec $$ Hlk₂ with ⟨Hγ, %n, Hc, %_⟩
    wp_pures
    wp_store
    wp_pures
    wp_apply L₂.release_spec γ₂ lk₂ (cellBody c₂) $$ [Hγ Hc]
    · iframe Hlk₂ Hγ
      iexists 1
      iframe Hc
      ipureintro; exact Or.inr rfl
    iintro -
    itrivial
  · -- The main thread: read each cell, under its lock.
    wp_pures
    wp_apply L₁.acquire_spec $$ Hlk₁ with ⟨Hγ, %n₁, Hc, %hn₁⟩
    wp_pures
    wp_load
    wp_pures
    wp_apply L₁.release_spec γ₁ lk₁ (cellBody c₁) $$ [Hγ Hc]
    · iframe Hlk₁ Hγ
      iexists n₁
      iframe Hc %hn₁
    iintro -
    wp_pures
    wp_apply L₂.acquire_spec $$ Hlk₂ with ⟨Hγ, %n₂, Hc, %hn₂⟩
    wp_pures
    wp_load
    wp_pures
    wp_apply L₂.release_spec γ₂ lk₂ (cellBody c₂) $$ [Hγ Hc]
    · iframe Hlk₂ Hγ
      iexists n₂
      iframe Hc %hn₂
    iintro -
    wp_pures
    iapply HΦ
    ipureintro
    exact ⟨n₁, n₂, rfl, hn₁, hn₂⟩

/-! ## Closed at both implementations -/

/-- The standard signature with the tokens of the spin lock and the ghost state of the ticket
lock. -/
abbrev twoLockSig : Sig :=
  heapSig (ExtRes := GenMap TokenR × GenMap HeapLang.TicketLock.TicketR)

/-- The client with a spin lock and a ticket lock is safe from every state and returns a pair of
`0`s and `1`s. -/
theorem twoLockClient_adequate (σ : State) :
    Adequate (twoLockClient twoLockSig HeapLang.SpinLock.instLock HeapLang.TicketLock.instLock) σ
      (fun v => ∃ n₁ n₂ : Int, v = hl_val((#n₁, #n₂)) ∧ (n₁ = 0 ∨ n₁ = 1) ∧
        (n₂ = 0 ∨ n₂ = 1)) :=
  Sig.triple_adequacy (twoLockClient_spec _ _) σ

end Examples.TwoLocks
end NoStepIndex

end
