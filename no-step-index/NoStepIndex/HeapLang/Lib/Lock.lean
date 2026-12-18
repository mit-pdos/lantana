module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # The interface of a lock

Iris-Lean's interface of a lock (`Iris.HeapLang.Lib.Lock`), at a signature `S`: its three
programs, the handle `isLock γ lk R` (the lock `lk`, under the ghost name `γ`, protects `R`), the
token `locked γ` of the thread that holds it, their laws, and the three specifications as
triples. A client is written against the interface, `[Lock S]`, and is closed at an instance
(`SpinLock.instLock`).

The protected resource is a code, `R : S.Code`, so that one interface covers a proposition with a
rank, `↑P` (the reading is `P`), and a resource that mentions what is known, such as a stored
program (the reading is its meaning at the knowledge). The specifications read `R` at the
knowledge `G` of the weakest precondition (`[R.Reads P]`, the reading `P G`), so they name it:
`{{ … }} e @ G; ⊤ {{ … }}`.

Beside Iris-Lean's class: the ghost state a lock needs is asked by its instance, not by a field
`lockG`; there is no `locked_timeless` (no later) and in its place `locked` has the rank `0`, so
an invariant stores it; there is no `isLock_iff`: an invariant is the ownership of a stored code,
not an accessor, so its content does not change, and Iris-Lean uses that law only for
contractivity, which has no counterpart without a step index.

## Main statements
`Lock`, `Lock.newlock_spec` -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open Formula
open scoped Sig

/-- A lock at the signature `S`: its programs, its handle and token, and their specifications. -/
class Lock (S : Sig) where
  /-- Make a lock. -/
  newlock : Val
  /-- Take a lock, waiting until it is free. -/
  acquire : Val
  /-- Give a lock back. -/
  release : Val
  /-- The ghost names of the locks. -/
  name : Type
  /-- The lock `lk`, under the name `γ`, protects the code `R`. -/
  isLock (γ : name) (lk : Val) (R : S.Code) : S.iProp
  /-- The lock under the name `γ` is held. -/
  locked (γ : name) : S.iProp
  /-- The handle is persistent. -/
  isLock_persistent (γ : name) (lk : Val) (R : S.Code) : Persistent (isLock γ lk R)
  /-- The token is first-order: it has the rank `0`, and an invariant stores it. -/
  locked_hasRank (γ : name) : HasRank (locked γ) Rank.zero
  /-- The token is held once. -/
  locked_exclusive (γ : name) : locked γ ∗ locked γ ⊢ False
  /-- Making a lock gives its handle for every code, from the reading of the code at the
  knowledge, when that reading is given: the initialization is delayed. -/
  newlock_spec_delay_init {G : S.Know} :
    {{ True }} hl(v(&newlock) #()) @ G; ⊤
    {{ lk γ, RET lk; ∀ (R : S.Code) (E : NSet Name), R.pred G ={E}=∗[G] isLock γ lk R }}
  /-- Taking the lock gives the token and the reading of `R`. -/
  acquire_spec {G : S.Know} (γ : name) (lk : Val) (R : S.Code) {P : S.Know → S.iProp}
    [R.Reads P] :
    {{ isLock γ lk R }} hl(v(&acquire) v(&lk)) @ G; ⊤ {{ RET hl_val(#()); locked γ ∗ P G }}
  /-- Giving the lock back takes the token and the reading of `R`. -/
  release_spec {G : S.Know} (γ : name) (lk : Val) (R : S.Code) {P : S.Know → S.iProp}
    [R.Reads P] :
    {{ isLock γ lk R ∗ locked γ ∗ P G }} hl(v(&release) v(&lk)) @ G; ⊤
    {{ RET hl_val(#()); True }}

attribute [instance] Lock.isLock_persistent Lock.locked_hasRank

namespace Lock

variable {S : Sig} [lk : Lock S] {G : S.Know} {P : S.Know → S.iProp}

/-- Making a lock takes the reading of `R` and gives the handle. -/
theorem newlock_spec (R : S.Code) [h : R.Reads P] :
    {{ P G }} hl(v(&lk.newlock) #()) @ G; ⊤ {{ v γ, RET v; lk.isLock γ v R }} := by
  intro J r g
  iintro %Φ HR HΦ
  iapply gwp_fupd
  iapply lk.newlock_spec_delay_init $$ [//]
  iintro %v %γ Hinit
  rw [← h.pred_eq]
  imod Hinit $$ %R %⊤ HR with Hlk
  imodintro
  iapply HΦ $$ Hlk

end Lock

end NoStepIndex

end
