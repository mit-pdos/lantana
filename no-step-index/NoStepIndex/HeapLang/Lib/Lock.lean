module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # The interface of a lock

Iris-Lean's interface of a lock (`Iris.HeapLang.Lib.Lock`): three programs, the handle
`isLock γ lk R`, the token `locked γ`, their laws and the specifications. The protected resource is
a code `R : S.Code`, so that it may mention what is known, such as a stored program; the
specifications take its meaning at the knowledge `G` of the weakest precondition. The token has
the rank `0` where Iris-Lean asks it to be timeless, and the handle has a code, so that a lock may
protect a lock.

## Main statements
`Lock`, `Lock.newlock_spec` -/

@[expose] public section

namespace NoStepIndex
namespace HeapLang
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open Formula
open scoped Sig

/-- A lock at the signature `S`: its programs, handle and token, their laws and specifications. -/
class Lock (S : Sig) where
  /-- Make a lock. -/
  newlock : Val
  /-- Take a lock, waiting until it is free. -/
  acquire : Val
  /-- Give a lock back. -/
  release : Val
  /-- The ghost names of the locks. -/
  name : Type
  /-- The lock `lk`, of the name `γ`, protects the code `R`. -/
  isLock (γ : name) (lk : Val) (R : S.Code) : S.iProp
  /-- The lock of the name `γ` is held. -/
  locked (γ : name) : S.iProp
  /-- The handle is persistent. -/
  isLock_persistent (γ : name) (lk : Val) (R : S.Code) : Persistent (isLock γ lk R)
  /-- The handle has a code: a code stores it under its name. -/
  isLock_hasCode (γ : name) (lk : Val) (R : S.Code) : HasCode S.level (isLock γ lk R)
  /-- The token has the rank `0`: a code stores it. -/
  locked_hasRank (γ : name) : HasRank (locked γ) Rank.zero
  /-- The token is held once. -/
  locked_exclusive (γ : name) : locked γ ∗ locked γ ⊢ False
  /-- Making a lock, with the initialization delayed: the handle is made at any mask once the
  meaning of `R` is given. -/
  newlock_spec_delay_init {G : S.Know} (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    {{ True }} hl(&newlock #()) @ G ; ⊤
    {{ lk γ, RET lk; ∀ E : NSet Name, P G ={E}=∗[G] isLock γ lk R }}
  /-- Taking the lock gives the token and the meaning of `R`. -/
  acquire_spec {G : S.Know} (γ : name) (lk : Val) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] :
    {{ isLock γ lk R }} hl(&acquire &lk) @ G ; ⊤ {{ RET hl_val(#()); locked γ ∗ P G }}
  /-- Giving the lock back takes the token and the meaning of `R`. -/
  release_spec {G : S.Know} (γ : name) (lk : Val) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] :
    {{ isLock γ lk R ∗ locked γ ∗ P G }} hl(&release &lk) @ G ; ⊤
    {{ RET hl_val(#()); True }}

attribute [instance_reducible] Lock.isLock_hasCode
attribute [instance] Lock.isLock_persistent Lock.isLock_hasCode Lock.locked_hasRank

namespace Lock

variable {S : Sig} [L : Lock S] {G : S.Know} {P : S.Know → S.iProp}

theorem newlock_spec (R : S.Code) [R.Means P] :
    {{ P G }} hl(&L.newlock #()) @ G ; ⊤ {{ lk γ, RET lk; L.isLock γ lk R }} := by
  wp_start
  iintro %Φ HR HΦ
  iapply Sig.wp_fupd
  iapply L.newlock_spec_delay_init R $$ [//]
  iintro %lk %γ Hinit
  imod Hinit $$ %⊤ HR
  iapply HΦ $$ Hinit

end Lock

end HeapLang
end NoStepIndex

end
