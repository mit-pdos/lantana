module

public import NoStepIndex.HeapLang.Lib.Lock
public import NoStepIndex.Model.Ghost.Named
public import Iris.Algebra.Auth
public import Iris.Algebra.Excl
public import Iris.Algebra.LeibnizSet
public import Iris.Std.GenSetsInstances

/-! # A ticket lock

Iris-Lean's ticket lock (`Iris.HeapLang.Lib.TicketLock`) at a signature `S` whose base has its
ghost state `TicketR`, `[Component (GenMap TicketR) S.Base]`: a lock is two cells, the ticket
served `lo` and the next ticket `ln`; `acquire` takes the next ticket by a compare and exchange
of `ln` and waits until `lo` serves it (`waitLoop`), and `release` serves the next ticket. The
ghost state is Iris-Lean's, owned by name in the base (`own γ a`, of the rank `0`): the authority
over the tickets handed out, `auth n`, the right to enter, `owner`, and each ticket, `ticket x`.

The lock protects a code `R`. The body of its invariant, `lockInv γ lo ln R`, is the code of "the
cell `lo` holds `o`, the cell `ln` holds `n`, the tickets below `n` are handed out, and either the
right to enter with `R` or the ticket `o` is in the invariant"; the handle `isLock γ lk R` is that
invariant, in the namespace `ticketLockN`, for the cells of `lk`.

The specifications are Iris-Lean's, as triples at the knowledge `G` at which they take the
meaning of `R`; the loops of `waitLoop` and of `acquire` are proved by the coinduction of the
weakest precondition (`wp_cofix`), in the place of Löb induction. The ticket lock is the second
instance of the interface of a lock (`instLock`), beside the spin lock.

Iris-Lean's `TicketLockF` and `TicketLockG` have no counterpart: the ghost state is first-order,
a member of the base. Nor have `instOwnerTimeless`, `instLockedTimeless`, `lockInv_mono` and
`isLock_iff`: there is no later to strip (the token has a rank, `locked_hasRank`), and `R` is a
code, given by its meaning, not a proposition to rewrite under the invariant.

## Main statements
`newlock_spec`, `waitLoop_spec`, `acquire_spec`, `release_spec`, `instLock` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.TicketLock
open Iris Iris.BI Iris.ProofMode ORA Iris.Std Excl DisjointLeibnizSet LawfulSet
open Iris.HeapLang (Loc Val BaseLit)
open HeapLangNotation
open Formula
open scoped Sig

/-- Wait until the ticket `x` is the one served. -/
def waitLoop : Val :=
  hl_val(rec waitLoop x lk := let o := !fst(lk); if x = o then #() else waitLoop x lk)

/-- Make a lock: the ticket served and the next ticket, both `0`. -/
def newlock : Val := hl_val(λ _, (ref(#0), ref(#0)))

/-- Take the lock: take the next ticket, then wait until it is served. -/
def acquire : Val :=
  hl_val(rec acquire lk :=
    let n := !snd(lk);
    if cas(snd(lk), n, n + #1) then v(&waitLoop) n lk else acquire lk)

/-- Give the lock back: serve the next ticket. -/
def release : Val := hl_val(λ lk, fst(lk) ← !fst(lk) + #1)

/-- The tickets: finite sets of natural numbers. -/
abbrev Tickets := Std.ExtTreeSet Nat compare

/-- The ghost state of a lock: the right to enter the critical section, and the set of the
tickets handed out. -/
abbrev TicketR := Auth (Option (Excl Unit) × DisjointLeibnizSet Tickets)

/-- The namespace of the invariants of the ticket locks. -/
abbrev ticketLockN : Namespace := nroot.@"ticket_lock"

section Predicates

variable {S : Sig} [Component (GenMap TicketR) S.Base]

/-- Ownership of `a` under the name `γ`. -/
abbrev own (γ : GName) (a : TicketR) : S.iProp := ownBaseNamed γ a

/-- The authority: the tickets `0, …, n - 1` have been handed out. -/
abbrev auth (n : Nat) : TicketR := ● (some (excl ()), .valid (setSeq 0 n))

/-- The right to enter the critical section, held by whoever is served. -/
abbrev owner : TicketR := ◯ (some (excl ()), ∅)

/-- The ticket `x` has been handed out. -/
abbrev ticket (x : Nat) : TicketR := ◯ (none, .valid {x})

/-- The body of the invariant of the lock of the cells `lo` (the ticket served) and `ln` (the next
ticket), which protects `R`: the authority over the tickets below `n`, and either the right to
enter with `R`, or the ticket served. -/
abbrev lockInv (γ : GName) (lo ln : Loc) (R : S.Code) : S.Code :=
  code(∃ o n : Nat, lo ↦ hl_val(#(o : Int)) ∗ ln ↦ hl_val(#(n : Int)) ∗ own γ (auth n) ∗
    (own γ owner ∗ R ∨ own γ (ticket o)))

/-- The lock `lk`, of the name `γ`, protects `R`: the invariant of its two cells. -/
def isLock (γ : GName) (lk : Val) (R : S.Code) : S.iProp :=
  iprop(∃ lo ln : Loc, ⌜lk = hl_val((#lo, #ln))⌝ ∗ inv ticketLockN (lockInv γ lo ln R))

/-- The ticket `x` of the lock of the name `γ` has been handed out. -/
def issued (γ : GName) (x : Nat) : S.iProp := own γ (ticket x)

/-- The lock of the name `γ` is held: the right to enter. -/
def locked (γ : GName) : S.iProp := own γ owner

/-- The handle is persistent. -/
instance isLock_persistent (γ : GName) (lk : Val) (R : S.Code) :
    Persistent (isLock γ lk R) := by
  unfold isLock; infer_instance

/-- The token has the rank `0`. -/
instance locked_hasRank (γ : GName) : HasRank (locked (S := S) γ) Rank.zero := by
  unfold locked; infer_instance

/-! ## Ghost-state lemmas -/

/-- Owning two elements at once gives the validity of their composition. -/
private theorem own_op_valid {γ : GName} {a₁ a₂ : TicketR} :
    own (S := S) γ a₁ ∗ own γ a₂ ⊢ ⌜✓ (a₁ • a₂)⌝ :=
  ownNamed_op.2.trans ownNamed_valid

/-- Only one thread at a time holds the right to enter the critical section. -/
private theorem own_owner_exclusive {γ : GName} : own (S := S) γ owner ∗ own γ owner ⊢ False :=
  own_op_valid.trans <| pure_elim' fun h => (Auth.frag_op_valid.mp h).1.elim

/-- A ticket is handed out at most once. -/
private theorem own_ticket_exclusive {γ : GName} {x : Nat} :
    own (S := S) γ (ticket x) ∗ own γ (ticket x) ⊢ False :=
  own_op_valid.trans <| pure_elim' fun h => (disjoint_singleton_left.mp
    (valid_op_iff_disj.mp (Auth.frag_op_valid.mp h).2) (mem_singleton.mpr rfl)).elim

/-- The token is held once. -/
theorem locked_exclusive (γ : GName) : locked (S := S) γ ∗ locked γ ⊢ False :=
  own_owner_exclusive

end Predicates

/-! ## To move to the interface

Iris-Lean's `iOwn_alloc` for the ownership under a name in the base: `Model/Ghost/Named.lean`
has the allocation only at `ownNamed c γ`, at a family of elements (`ownNamed_alloc`), whose
component `c` the proof mode does not find from the goal. -/

section ToMove

universe u v w
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {A : Type w} [CMRA A] [Component (GenMap A) B]

/-- A valid element is owned at a fresh name, in the base. -/
private theorem ownBaseNamed_alloc {a : A} (ha : ✓ a) :
    ⊢ |==> ∃ γ, (ownBaseNamed γ a : IProp I B GF) :=
  ownNamed_alloc fun _ => ha

end ToMove

section Specs

variable {S : Sig} [Component (GenMap TicketR) S.Base] {G : S.Know}

/-- Making a lock gives, for every code `R`, its handle from the meaning of `R`: the
initialization is delayed. -/
theorem newlock_spec :
    {{ True }} hl(v(&newlock) #()) @ G ; ⊤
    {{ lk γ, RET lk; ∀ (R : S.Code) (E : NSet Name), R.pred G ={E}=∗[G] isLock γ lk R }} := by
  wp_start
  iintro %Φ - HΦ
  wp_rec
  wp_alloc ln with Hln
  wp_alloc lo with Hlo
  imod ownBaseNamed_alloc (a := auth 0 • owner)
    (Auth.auth_both_valid_2 ⟨trivial, trivial⟩ (inc_refl _)) with ⟨%γ, Hγ⟩
  wp_pures
  iapply HΦ $$ %_ %γ
  imodintro
  iintro %R %E HR
  icases ownNamed_op.1 $$ Hγ with ⟨Hauth, Howner⟩
  imod Sig.inv_alloc ticketLockN (lockInv γ lo ln R) $$ [Hlo Hln Hauth Howner HR] with #Hinv
  · iexists 0, 0
    iframe Hlo Hln Hauth
    ileft
    iframe
  imodintro
  unfold isLock
  iexists lo, ln
  iframe Hinv
  ipureintro; rfl

/-- Waiting with the ticket `x` gives the token and the meaning of `R`, once `x` is served. -/
theorem waitLoop_spec (γ : GName) (lk : Val) (x : Nat) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] :
    {{ isLock γ lk R ∗ issued γ x }} hl(v(&waitLoop) #(x : Int) v(&lk)) @ G ; ⊤
    {{ RET hl_val(#()); locked γ ∗ P G }} := by
  wp_start
  unfold isLock issued locked
  iintro %Φ ⟨⟨%lo, %ln, %hlk, #Hinv⟩, Hissued⟩ HΦ
  subst hlk
  wp_cofix as IH
  wp_rec
  wp_pures
  wp_bind (!_)
  iinv Hinv with ⟨%o, %n, Hlo, Hln, Hauth, Hstate⟩ Hclose
  wp_load
  by_cases hxo : x = o
  · subst hxo
    icases Hstate with (⟨Howner, HR⟩ | Hissued')
    · imod Hclose $$ [Hlo Hln Hauth Hissued] with -
      · iexists x, n
        iframe Hlo Hln Hauth
        iright
        iexact Hissued
      imodintro
      wp_pures
      imodintro
      iapply HΦ
      iframe
    · iexfalso
      iapply own_ticket_exclusive $$ [$Hissued $Hissued']
  · imod Hclose $$ [Hlo Hln Hauth Hstate] with -
    · iexists o, n
      iframe
    imodintro
    wp_pures
    isimp only [Int.natCast_inj, hxo, decide_false]
    wp_pures
    iapply IH $$ Hissued HΦ

/-- Taking the lock gives the token and the meaning of `R`. -/
theorem acquire_spec (γ : GName) (lk : Val) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    {{ isLock γ lk R }} hl(v(&acquire) v(&lk)) @ G ; ⊤ {{ RET hl_val(#()); locked γ ∗ P G }} := by
  wp_start
  unfold isLock
  iintro %Φ ⟨%lo, %ln, %hlk, #Hinv⟩ HΦ
  subst hlk
  wp_cofix as IH
  wp_rec
  wp_pures
  wp_bind (!_)
  iinv Hinv with ⟨%o, %n, Hlo, Hln, Hauth, Hstate⟩ Hclose
  wp_load
  imod Hclose $$ [Hlo Hln Hauth Hstate] with -
  · iexists o, n
    iframe
  imodintro
  wp_pures
  wp_bind (cmpXchg(_, _, _))
  iinv Hinv with ⟨%o', %n', Hlo, Hln, Hauth, Hstate⟩ Hclose
  wp_cmpxchg with hsuc hfail
  · obtain rfl : n' = n := by
      simp only [Val.lit.injEq, BaseLit.int.injEq] at hsuc; omega
    have hupd : (auth n' : TicketR) ~~> auth (n' + 1) • ticket n' := by
      refine Auth.auth_update_alloc ?_
      rw [setSeq_succ, Nat.zero_add]
      exact LocalUpdate.prod_2 _ _
        (localUpdate_alloc_empty_of_disj _ _ (disjoint_singleton_setSeq (by omega)))
    imod ownNamed_update hupd $$ Hauth with Hγ
    icases ownNamed_op.1 $$ Hγ with ⟨Hauth, Hissued⟩
    imod Hclose $$ [Hlo Hln Hauth Hstate] with -
    · iexists o', n' + 1
      rw [Int.natCast_succ]
      iframe
    imodintro
    wp_pures
    wp_apply waitLoop_spec γ hl_val((#lo, #ln)) n' R $$ [Hissued]
    · unfold isLock issued
      iframe Hissued
      iexists lo, ln
      iframe Hinv
      ipureintro; rfl
    iexact HΦ
  · imod Hclose $$ [Hlo Hln Hauth Hstate] with -
    · iexists o', n'
      iframe
    imodintro
    wp_pures
    iapply IH $$ HΦ

/-- Giving the lock back takes the token and the meaning of `R`. -/
theorem release_spec (γ : GName) (lk : Val) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    {{ isLock γ lk R ∗ locked γ ∗ P G }} hl(v(&release) v(&lk)) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  unfold isLock locked
  iintro %Φ ⟨⟨%lo, %ln, %hlk, #Hinv⟩, Howner, HR⟩ HΦ
  subst hlk
  wp_rec
  wp_pures
  wp_bind (!_)
  iinv Hinv with ⟨%o, %n, Hlo, Hln, Hauth, Hstate⟩ Hclose
  wp_load
  imod Hclose $$ [Hlo Hln Hauth Hstate] with -
  · iexists o, n
    iframe
  imodintro
  wp_pures
  iinv Hinv with ⟨%o', %n', Hlo, Hln, Hauth, Hstate⟩ Hclose
  wp_store
  icases Hstate with (⟨Howner', -⟩ | Hissued)
  · iexfalso
    iapply own_owner_exclusive $$ [$Howner $Howner']
  imod Hclose $$ [Hlo Hln Hauth Howner HR] with -
  · iexists o + 1, n'
    rw [Int.natCast_succ]
    iframe Hlo Hln Hauth
    ileft
    iframe
  imodintro
  iapply HΦ
  itrivial

end Specs

/-- The ticket lock, an instance of the interface of a lock. -/
@[instance_reducible] def instLock {S : Sig} [Component (GenMap TicketR) S.Base] : Lock S where
  newlock := newlock
  acquire := acquire
  release := release
  name := GName
  isLock := isLock
  locked := locked
  isLock_persistent := isLock_persistent
  locked_hasRank := locked_hasRank
  locked_exclusive := locked_exclusive
  newlock_spec_delay_init := newlock_spec
  acquire_spec := acquire_spec
  release_spec := release_spec

end HeapLang.TicketLock
end NoStepIndex

end
