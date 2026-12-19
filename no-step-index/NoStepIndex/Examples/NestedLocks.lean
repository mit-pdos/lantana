module

public import NoStepIndex.Examples.TwoLocks

/-! # A lock in a lock

An outer lock protects a cell that holds an inner lock, its counter and its handle (`cellCode`):
three invariants nested, the outer lock's storing the handle of the inner lock's, which stores the
counter. Workers take the inner lock through the handle that the outer lock gives, while a thread
replaces the inner lock by a fresh one. The handle, which holds an invariant, is stored by its
code (`Lock.isLock_hasCode`); the proof is Iris's, which has no later either. Closed with the spin
lock outside and the ticket lock inside (`nestedLocks_adequate`). -/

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

theorem work_spec (Lo Li : Lock S) {G : S.Know} (γ : Lo.name) (c : Loc) (lko : Val) :
    {{ Lo.isLock γ lko (cellCode Li c) }} hl(&(work Lo Li) #c &lko) @ G ; ⊤
    {{ (n : Int), RET hl_val(#n); ⌜0 < n⌝ }} := by
  wp_start
  iintro %Φ #Hlko HΦ
  wp_rec
  wp_smart_apply Lo.acquire_spec $$ Hlko with ⟨Hγ, %γi, %lki, %d, Hc, #Hlki⟩
  wp_load
  wp_smart_apply Lo.release_spec $$ [$Hlko $Hγ Hc] with -
  · iexists γi, lki, d
    iframe Hc Hlki
  wp_smart_apply Li.acquire_spec $$ Hlki with ⟨Hγi, %n, Hd, %hn⟩
  wp_load
  wp_store
  wp_smart_apply Li.release_spec $$ [$Hlki $Hγi Hd] with -
  · iexists 1 + n
    iframe Hd
    ipureintro; omega
  wp_pures
  iapply HΦ
  ipureintro; omega

theorem replace_spec (Lo Li : Lock S) {G : S.Know} (γ : Lo.name) (c : Loc) (lko : Val) :
    {{ Lo.isLock γ lko (cellCode Li c) }} hl(&(replace Lo Li) #c &lko) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Φ #Hlko HΦ
  wp_rec
  wp_alloc d with Hd
  wp_smart_apply Li.newlock_spec (counterCode d) $$ [Hd] with %lki %γi #Hlki
  · iexists 0
    iframe Hd
    ipureintro; omega
  wp_smart_apply Lo.acquire_spec $$ Hlko with ⟨Hγ, %γi', %lki', %d', Hc, -⟩
  wp_store
  wp_smart_apply Lo.release_spec $$ [$Hlko $Hγ Hc]
  · iexists γi, lki, d
    iframe Hc Hlki
  iexact HΦ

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
  · wp_apply work_spec $$ Hlko with %_ -
    itrivial
  wp_pures
  wp_fork
  · wp_apply replace_spec $$ Hlko with -
    itrivial
  wp_smart_apply work_spec $$ Hlko with %n %hn
  iapply HΦ
  ipureintro
  exact ⟨n, rfl, hn⟩

/-! ## Closed at the spin lock outside and the ticket lock inside -/

theorem nestedLocks_adequate (σ : State) :
    Adequate (nestedLocks twoLockSig HeapLang.SpinLock.instLock HeapLang.TicketLock.instLock) σ
      (fun v => ∃ n : Int, v = hl_val(#n) ∧ 0 < n) :=
  Sig.triple_adequacy (nestedLocks_spec _ _) σ

end Examples.NestedLocks
end NoStepIndex

end
