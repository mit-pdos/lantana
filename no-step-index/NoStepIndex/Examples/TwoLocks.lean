module

public import NoStepIndex.Examples.LockClient
public import NoStepIndex.HeapLang.Lib.TicketLock

/-! # The interface of a lock at its two instances

The clients of `Examples/LockClient.lean` closed at the ticket lock with no change to their proofs
(`counterClient_ticket_adequate`, `callbackClient_ticket_adequate`), and a client with two locks
closed at one signature with the spin lock for the first and the ticket lock for the second
(`twoLockClient_adequate`). -/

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

instance : Lock ticketSig := HeapLang.TicketLock.instLock

theorem counterClient_ticket_adequate (σ : State) :
    Adequate (counterClient ticketSig) σ (fun v => v = hl_val(#0) ∨ v = hl_val(#1)) :=
  Sig.triple_adequacy counterClient_spec σ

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
  let lk₁ := &L₁.newlock #();
  let lk₂ := &L₂.newlock #();
  fork(&L₁.acquire lk₁; c₁ ← #1; &L₁.release lk₁;
    &L₂.acquire lk₂; c₂ ← #1; &L₂.release lk₂);
  &L₁.acquire lk₁;
  let n₁ := !c₁;
  &L₁.release lk₁;
  &L₂.acquire lk₂;
  let n₂ := !c₂;
  &L₂.release lk₂;
  (n₁, n₂))

theorem twoLockClient_spec (L₁ L₂ : Lock S) :
    {{ emp }} (twoLockClient S L₁ L₂)
    {{ v, RET v; ⌜∃ n₁ n₂ : Int, v = hl_val((#n₁, #n₂)) ∧ (n₁ = 0 ∨ n₁ = 1) ∧
      (n₂ = 0 ∨ n₂ = 1)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold twoLockClient
  wp_alloc c₁ with Hc₁
  wp_alloc c₂ with Hc₂
  wp_smart_apply L₁.newlock_spec (cellBody c₁) $$ [Hc₁]
  · iexists 0
    iframe Hc₁
    ipureintro; exact Or.inl rfl
  iintro %lk₁ %γ₁ #Hlk₁
  wp_smart_apply L₂.newlock_spec (cellBody c₂) $$ [Hc₂]
  · iexists 0
    iframe Hc₂
    ipureintro; exact Or.inl rfl
  iintro %lk₂ %γ₂ #Hlk₂
  wp_pures
  wp_fork
  · -- The forked thread: store `1` into each cell, under its lock.
    wp_apply L₁.acquire_spec $$ Hlk₁ with ⟨Hγ, %n, Hc, %_⟩
    wp_store
    wp_smart_apply L₁.release_spec $$ [$Hlk₁ $Hγ Hc] with -
    · iexists 1
      iframe Hc
      ipureintro; exact Or.inr rfl
    wp_smart_apply L₂.acquire_spec $$ Hlk₂ with ⟨Hγ, %n, Hc, %_⟩
    wp_store
    wp_smart_apply L₂.release_spec $$ [$Hlk₂ $Hγ Hc] with -
    · iexists 1
      iframe Hc
      ipureintro; exact Or.inr rfl
    itrivial
  · -- The main thread: read each cell, under its lock.
    wp_smart_apply L₁.acquire_spec $$ Hlk₁ with ⟨Hγ, %n₁, Hc, %hn₁⟩
    wp_load
    wp_smart_apply L₁.release_spec $$ [$Hlk₁ $Hγ Hc] with -
    · iexists n₁
      iframe Hc %hn₁
    wp_smart_apply L₂.acquire_spec $$ Hlk₂ with ⟨Hγ, %n₂, Hc, %hn₂⟩
    wp_load
    wp_smart_apply L₂.release_spec $$ [$Hlk₂ $Hγ Hc] with -
    · iexists n₂
      iframe Hc %hn₂
    wp_pures
    iapply HΦ
    ipureintro
    exact ⟨n₁, n₂, rfl, hn₁, hn₂⟩

/-! ## Closed at both implementations -/

/-- The standard signature with the tokens of the spin lock and the ghost state of the ticket
lock. -/
abbrev twoLockSig : Sig :=
  heapSig (ExtRes := GenMap TokenR × GenMap HeapLang.TicketLock.TicketR)

theorem twoLockClient_adequate (σ : State) :
    Adequate (twoLockClient twoLockSig HeapLang.SpinLock.instLock HeapLang.TicketLock.instLock) σ
      (fun v => ∃ n₁ n₂ : Int, v = hl_val((#n₁, #n₂)) ∧ (n₁ = 0 ∨ n₁ = 1) ∧
        (n₂ = 0 ∨ n₂ = 1)) :=
  Sig.triple_adequacy (twoLockClient_spec _ _) σ

end Examples.TwoLocks
end NoStepIndex

end
