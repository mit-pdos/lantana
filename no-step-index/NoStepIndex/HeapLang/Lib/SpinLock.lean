module

public import NoStepIndex.HeapLang.Lib.Lock
public import NoStepIndex.Lib.Token

/-! # A spin lock

Iris-Lean's spin lock (`Iris.HeapLang.Lib.SpinLock`): `acquire` retries a compare and exchange
until the cell is free. The lock protects a code `R`; its invariant is `lockInv γ l R`, the two
states of the cell, and its handle `isLock γ lk R` has a code, so an invariant stores it. The
loop of `acquire` is proved by `wp_cofix`, where Iris uses Löb induction.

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

instance locked_hasRank (γ : GName) : HasRank (locked (S := S) γ) Rank.zero :=
  HasRank.token γ

/-- The body of the invariant of the lock of the cell `l`. An abbreviation, so that its meaning is
found from that of `R`; a disjunction, where Iris-Lean's is `∃ b : Bool`, so that `iinv` names
each state. -/
abbrev lockInv (γ : GName) (l : Loc) (R : S.Code) : S.Code :=
  code(l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ R)

/-- The lock `lk`, of the name `γ`, protects `R`: the invariant of its cell. -/
def isLock (γ : GName) (lk : Val) (R : S.Code) : S.iProp :=
  iprop(∃ l : Loc, ⌜lk = hl_val(#l)⌝ ∧ inv spinLockN (lockInv γ l R))

instance isLock_persistent (γ : GName) (lk : Val) (R : S.Code) :
    Persistent (isLock γ lk R) := by
  unfold isLock; infer_instance

instance isLock_hasCode (γ : GName) (lk : Val) (R : S.Code) :
    HasCode S.level (isLock γ lk R) := by
  unfold isLock; infer_instance

/-- Iris-Lean's `instLockedExclusive`. -/
theorem locked_exclusive (γ : GName) : locked (S := S) γ ∗ locked γ ⊢ False :=
  token_exclusive γ

end Predicates

section Specs

variable {S : Sig} [Component (GenMap TokenR) S.Base] {G : S.Know}

/-- The initialization is delayed: the handle is made once the meaning of `R` is given, at any
mask. -/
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

/-- Iris-Lean's `try_acquire_spec`. -/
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
