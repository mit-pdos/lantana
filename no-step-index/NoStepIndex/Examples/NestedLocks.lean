module

public import NoStepIndex.Examples.TwoLocks

/-! # A lock in a lock

An outer lock protects a cell `c` that holds an inner lock with the counter it protects, the pair
`(lki, d)`; the inner lock protects the counter `d`, which holds a natural number. A worker
(`work`) takes the outer lock, reads the inner lock and its counter out of the cell, gives the
outer lock back, then adds one to the counter under the inner lock and returns what it stored; a
thread replaces the inner lock by a fresh one with a fresh counter, under the outer lock
(`replace`). Two workers and the replacer run at once (`nestedLocks`): the main worker returns a
positive number (`nestedLocks_spec`), from every state (`nestedLocks_adequate`), with the spin lock
outside and the ticket lock inside.

The outer lock's resource holds the inner lock's handle under its name:
`code(∃ γ lk d, c ↦ (lk, d) ∗ Li.isLock γ lk (counterCode d))` (`cellCode`), the handle a leaf of
the code by its code (`Lock.isLock_hasCode`); the inner lock's resource is the counter. Taking the
outer lock gives the inner lock's handle, which the worker keeps, persistent, after it gives the
outer lock back, and with which it takes the inner lock. Three invariants are nested: the outer
lock's, which stores the handle of the inner lock's, which stores the counter.

Iris writes the same resource, `∃ γ lk d, c ↦ (lk, #d) ∗ is_lock γ lk (∃ n, d ↦ #n ∗ ⌜0 ≤ n⌝)`, an
invariant of any proposition; its `acquire` gives the resource with no later, the later of the
lock's invariant being stripped in the proof of the lock by the step of its compare and exchange,
and its proof of the client is this one, with no `▷`, `iNext` or Löb induction. Here the inner
handle, which holds an invariant, has the rank above the signature's and no native code: it is
stored by its code, and the proof is the same.

## Main statements
`work_spec`, `replace_spec`, `nestedLocks_spec`, `nestedLocks_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.NestedLocks
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig
open HeapLang (Lock)
open TwoLocks (twoLockSig)

variable {S : Sig}

/-! ## The programs -/

/-- Take the outer lock `lko`, read the inner lock and its counter out of the cell `c`, give the
outer lock back, add one to the counter under the inner lock, and return what it stored. -/
def work (Lo Li : Lock S) : Val := hl_val(λ c lko,
  &Lo.acquire lko;
  let p := !c;
  &Lo.release lko;
  &Li.acquire (fst(p));
  let n := #1 + !(snd(p));
  snd(p) ← n;
  &Li.release (fst(p));
  n)

/-- Make a fresh counter with a fresh inner lock, and put them in the cell `c` under the outer
lock `lko`. -/
def replace (Lo Li : Lock S) : Val := hl_val(λ c lko,
  let d := ref(#0);
  let lki := &Li.newlock #();
  &Lo.acquire lko;
  c ← (lki, d);
  &Lo.release lko)

/-- A counter under an inner lock in a cell under an outer lock: a worker and the replacer in
threads of their own, and a worker in the main thread. -/
def nestedLocks (S : Sig) (Lo Li : Lock S) : Exp := hl(
  let d := ref(#0);
  let lki := &Li.newlock #();
  let c := ref((lki, d));
  let lko := &Lo.newlock #();
  fork(&(work Lo Li) c lko);
  fork(&(replace Lo Li) c lko);
  &(work Lo Li) c lko)

/-! ## The resources of the locks -/

/-- The resource of the inner lock: the counter `d` holds a natural number. -/
abbrev counterCode (d : Loc) : S.Code :=
  code(∃ n : Int, d ↦ hl_val(#n) ∗ ⌜0 ≤ n⌝)

/-- The resource of the outer lock: the cell `c` holds an inner lock of `Li` and its counter,
with the inner lock's handle. -/
abbrev cellCode (Li : Lock S) (c : Loc) : S.Code :=
  code(∃ (γ : Li.name) (lk : Val) (d : Loc), c ↦ hl_val((&lk, #d)) ∗
    Li.isLock γ lk (counterCode d))

/-! ## The specifications -/

/-- A worker returns a positive number: the outer lock gives the inner lock's handle, which takes
the inner lock. -/
theorem work_spec (Lo Li : Lock S) {G : S.Know} (γ : Lo.name) (c : Loc) (lko : Val) :
    {{ Lo.isLock γ lko (cellCode Li c) }} hl(&(work Lo Li) #c &lko) @ G ; ⊤
    {{ (n : Int), RET hl_val(#n); ⌜0 < n⌝ }} := by
  wp_start
  iintro %Φ #Hlko HΦ
  unfold work
  wp_pures
  wp_apply Lo.acquire_spec $$ Hlko with ⟨Hγ, %γi, %lki, %d, Hc, #Hlki⟩
  wp_load
  wp_smart_apply Lo.release_spec γ lko (cellCode Li c) $$ [Hγ Hc]
  · iframe Hlko Hγ
    iexists γi, lki, d
    iframe Hc Hlki
  iintro -
  wp_pures
  wp_apply Li.acquire_spec $$ Hlki with ⟨Hγi, %n, Hd, %hn⟩
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_smart_apply Li.release_spec γi lki (counterCode d) $$ [Hγi Hd]
  · iframe Hlki Hγi
    iexists 1 + n
    iframe Hd
    ipureintro; omega
  iintro -
  wp_pures
  iapply HΦ
  ipureintro; omega

/-- The replacer puts a fresh inner lock with a fresh counter in the cell, under the outer
lock. -/
theorem replace_spec (Lo Li : Lock S) {G : S.Know} (γ : Lo.name) (c : Loc) (lko : Val) :
    {{ Lo.isLock γ lko (cellCode Li c) }} hl(&(replace Lo Li) #c &lko) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Φ #Hlko HΦ
  unfold replace
  wp_pures
  wp_alloc d with Hd
  wp_smart_apply Li.newlock_spec (counterCode d) $$ [Hd] with %lki %γi #Hlki
  · iexists 0
    iframe Hd
    ipureintro; omega
  wp_smart_apply Lo.acquire_spec $$ Hlko with ⟨Hγ, %γi', %lki', %d', Hc, -⟩
  wp_store
  wp_smart_apply Lo.release_spec γ lko (cellCode Li c) $$ [Hγ Hc]
  · iframe Hlko Hγ
    iexists γi, lki, d
    iframe Hc Hlki
  iintro -
  iapply HΦ
  itrivial

/-- The client returns a positive number, at every knowledge. -/
theorem nestedLocks_spec (Lo Li : Lock S) :
    {{ emp }} (nestedLocks S Lo Li) {{ v, RET v; ⌜∃ n : Int, v = hl_val(#n) ∧ 0 < n⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold nestedLocks
  wp_alloc d with Hd
  wp_smart_apply Li.newlock_spec (counterCode d) $$ [Hd] with %lki %γi #Hlki
  · iexists 0
    iframe Hd
    ipureintro; omega
  wp_alloc c with Hc
  wp_smart_apply Lo.newlock_spec (cellCode Li c) $$ [Hc] with %lko %γ #Hlko
  · iexists γi, lki, d
    iframe Hc Hlki
  wp_pures
  wp_fork
  · wp_apply work_spec Lo Li γ c lko $$ Hlko with %_ -
    itrivial
  wp_pures
  wp_fork
  · wp_apply replace_spec Lo Li γ c lko $$ Hlko with -
    itrivial
  wp_pures
  wp_apply work_spec Lo Li γ c lko $$ Hlko with %n %hn
  iapply HΦ
  ipureintro
  exact ⟨n, rfl, hn⟩

/-! ## Closed at the spin lock outside and the ticket lock inside -/

/-- With the spin lock outside and the ticket lock inside, the client is safe from every state
and returns a positive number. -/
theorem nestedLocks_adequate (σ : State) :
    Adequate (nestedLocks twoLockSig HeapLang.SpinLock.instLock HeapLang.TicketLock.instLock) σ
      (fun v => ∃ n : Int, v = hl_val(#n) ∧ 0 < n) :=
  Sig.triple_adequacy (nestedLocks_spec _ _) σ

end Examples.NestedLocks
end NoStepIndex

end
