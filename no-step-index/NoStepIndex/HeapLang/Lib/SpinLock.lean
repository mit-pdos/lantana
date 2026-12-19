module

public import NoStepIndex.HeapLang.Lib.Lock
public import NoStepIndex.Lib.Token

/-! # A spin lock

Iris-Lean's spin lock (`Iris.HeapLang.Lib.SpinLock`) at a signature `S` whose base has the tokens
of `Lib/Token.lean`: `acquire` tries the compare and exchange of the cell of the lock until it
finds the cell free. The lock protects a code `R`. The body of its invariant is the code written
as the proposition it means,
`lockInv γ l R := code(l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ R)`, an
abbreviation, so that what it means is found from the meaning of `R`. It is the disjunction of the
two states of the cell, where Iris-Lean's is
`∃ b : Bool, (l ↦ some hl_val(#b)) ∗ (if b then True else locked γ ∗ R)`, so that the pattern of
`iinv` names each state and no proof rewrites the test. The handle
`isLock γ lk R` is that invariant, `inv spinLockN (lockInv γ l R)`, for the cell of `lk`, and has a
code found from its definition (`isLock_hasCode`), so that a code stores it,
`code(c ↦ lk ∗ isLock γ lk R)`, and an invariant that stores it opens to it under its name. The lock
held, `locked γ`, is the token of `γ`, an abbreviation, so that `iframe` frames the token as it.

The specifications are Iris-Lean's, as triples at the knowledge `G` at which they take the
meaning of `R`; the loop of `acquire` is proved by the coinduction of the weakest precondition
(`wp_cofix`), in the place of Löb induction. The spin lock is an instance of the interface of a
lock (`instLock`).

Iris-Lean's `SpinLockG` has no counterpart: the tokens are a member of the base. Nor have
`instLockedTimeless` (the token has a rank, `locked_hasRank`) and `is_lock_iff` (there is no
contractivity to prove).

## Main statements
`newlock_spec`, `tryAcquire_spec`, `acquire_spec`, `release_spec`, `instLock` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.SpinLock
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Loc Val)
open HeapLangNotation
open Formula
open scoped Sig

/-- Make a lock: a free cell. -/
def newlock : Val := hl_val(λ _, ref(#false))

/-- Try once to take the lock. -/
def tryAcquire : Val := hl_val(λ l, snd(cmpXchg(l, #false, #true)))

/-- Take the lock, trying until it is free. -/
def acquire : Val := hl_val(rec acquire l := if &tryAcquire l then #() else acquire l)

/-- Give the lock back. -/
def release : Val := hl_val(λ l, l ← #false)

/-- The namespace of the invariants of the spin locks (Iris-Lean's `spinlockN`). -/
abbrev spinLockN : Namespace := nroot.@"spinlock"

section Predicates

variable {S : Sig} [Component (GenMap TokenR) S.Base]

/-- The lock of the name `γ` is held: its token. An abbreviation, so that the token frames it. -/
abbrev locked (γ : GName) : S.iProp := token γ

/-- The token has the rank `0`. -/
instance locked_hasRank (γ : GName) : HasRank (locked (S := S) γ) Rank.zero :=
  HasRank.token γ

/-- The body of the invariant of the lock of the cell `l`, which protects `R`: the cell holds
`true`, or it holds `false` with the token and `R`. -/
abbrev lockInv (γ : GName) (l : Loc) (R : S.Code) : S.Code :=
  code(l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ R)

/-- The lock `lk`, of the name `γ`, protects `R`: the invariant of its cell. -/
def isLock (γ : GName) (lk : Val) (R : S.Code) : S.iProp :=
  iprop(∃ l : Loc, ⌜lk = hl_val(#l)⌝ ∧ inv spinLockN (lockInv γ l R))

/-- The handle is persistent. -/
instance isLock_persistent (γ : GName) (lk : Val) (R : S.Code) :
    Persistent (isLock γ lk R) := by
  unfold isLock; infer_instance

/-- The handle has a code, found from its definition: a code stores it under its name. -/
instance isLock_hasCode (γ : GName) (lk : Val) (R : S.Code) :
    HasCode S.level (isLock γ lk R) := by
  unfold isLock; infer_instance

/-- The token is held once (Iris-Lean's `instLockedExclusive`). -/
theorem locked_exclusive (γ : GName) : locked (S := S) γ ∗ locked γ ⊢ False :=
  token_exclusive γ

end Predicates

section Specs

variable {S : Sig} [Component (GenMap TokenR) S.Base] {G : S.Know}

/-- Making a lock gives its handle for `R` once the meaning of `R` is given, at any mask: the
initialization is delayed (Iris-Lean's `newlock_spec`). -/
theorem newlock_spec (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    {{ True }} hl(&newlock #()) @ G ; ⊤
    {{ lk γ, RET lk; ∀ E : NSet Name, P G ={E}=∗[G] isLock γ lk R }} := by
  wp_start
  iintro %Φ - HΦ
  wp_rec
  imod token_alloc with ⟨%γ, Hγ⟩
  wp_alloc l with Hl
  imodintro
  iapply HΦ
  iintro %E HR
  imod Sig.inv_alloc spinLockN (lockInv γ l R) $$ [Hl Hγ HR] with #Hinv
  · iright
    iframe
  imodintro
  unfold isLock
  iexists l
  iframe Hinv
  itrivial

/-- Trying to take the lock gives the token and the meaning of `R` if it succeeds (Iris-Lean's
`try_acquire_spec`). -/
theorem tryAcquire_spec (γ : GName) (lk : Val) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] :
    {{ isLock γ lk R }} hl(&tryAcquire &lk) @ G ; ⊤
    {{ (b : Bool), RET hl_val(#b); if b then locked γ ∗ P G else True }} := by
  wp_start
  iintro %Φ #Hlock HΦ
  wp_rec
  unfold isLock
  icases Hlock with ⟨%l, %rfl, #Hinv⟩
  wp_bind (cmpXchg(_, _, _))
  iinv Hinv with (Hl | ⟨Hl, Hγ, HR⟩)
  · wp_cmpxchg_fail
    iintro !> {$Hl}
    wp_pures
    iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  · wp_cmpxchg_suc
    iintro !> {$Hl}
    wp_pures
    iapply HΦ
    simp only [↓reduceIte]
    iframe

/-- Taking the lock gives the token and the meaning of `R`. -/
theorem acquire_spec (γ : GName) (lk : Val) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    {{ isLock γ lk R }} hl(&acquire &lk) @ G ; ⊤ {{ RET hl_val(#()); locked γ ∗ P G }} := by
  wp_start
  iintro %Φ #Hlock HΦ
  wp_cofix as IH
  wp_rec
  wp_apply tryAcquire_spec $$ Hlock with %b Hb
  cases b
  · wp_pure
    iapply IH $$ HΦ
  · wp_pure
    simp only [↓reduceIte]
    iapply HΦ $$ Hb

/-- Giving the lock back takes the token and the meaning of `R`. -/
theorem release_spec (γ : GName) (lk : Val) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    {{ isLock γ lk R ∗ locked γ ∗ P G }} hl(&release &lk) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Φ ⟨#Hlock, Hγ, HR⟩ HΦ
  wp_rec
  unfold isLock
  icases Hlock with ⟨%l, %rfl, #Hinv⟩
  iinv Hinv with (Hl | ⟨Hl, -⟩)
  all_goals
    wp_store
    imodintro
    isplitl [Hl Hγ HR]
    · iright; iframe
    iapply HΦ
    itrivial

end Specs

/-- The spin lock, an instance of the interface of a lock. -/
@[instance_reducible] def instLock {S : Sig} [Component (GenMap TokenR) S.Base] : Lock S where
  newlock := newlock
  acquire := acquire
  release := release
  name := GName
  isLock := isLock
  locked := locked
  isLock_persistent := isLock_persistent
  isLock_hasCode := isLock_hasCode
  locked_hasRank := locked_hasRank
  locked_exclusive := locked_exclusive
  newlock_spec_delay_init := newlock_spec
  acquire_spec := acquire_spec
  release_spec := release_spec

end HeapLang.SpinLock
end NoStepIndex

end
