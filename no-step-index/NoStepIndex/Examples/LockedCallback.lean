module

public import NoStepIndex.Examples.TwoLocks

/-! # A callback under a lock that holds a lock

An outer lock protects a cell that holds a callback with the known claim that it runs, and the
handle of an inner lock that protects a counter (`cellCode`): an invariant nested and impredicative
at once. The callback `tick` takes both locks, adds one to the counter and puts itself back in the
cell. Iris stores the weakest precondition of the callback and proves `tick` by Löb induction; here
the lock stores the claim, as a weakest precondition has no rank, and the claim of `tick` is known
from the outer lock's handle alone, by `Sig.known_cofix_pure_step` (`tick_known`). Closed with the
spin lock outside and the ticket lock inside (`ticks_adequate`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.LockedCallback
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

/-- Under the outer lock, add one to the counter under the inner lock and put itself back in the
cell. An abbreviation, so that it is the closure that `ticks` stores. -/
abbrev tick (Lo Li : Lock S) (lko lki : Val) (c d : Loc) : Val := hl_val(rec tick _ :=
  &Lo.acquire &lko; &Li.acquire &lki; #d ← #1 + !#d; &Li.release &lki; #c ← tick;
  &Lo.release &lko)

/-- The callback that does nothing. -/
def skip : Val := hl_val(λ _, #())

/-- Read the callback of the cell `c` under the outer lock `lko`, and call it. -/
def call (Lo : Lock S) : Val := hl_val(λ c lko,
  &Lo.acquire lko; let f := !c; &Lo.release lko; f #())

/-- A counter under an inner lock, a cell under an outer lock that holds `skip`, then `tick`; two
threads call the cell's callback, and the main thread reads the counter. -/
def ticks (S : Sig) (Lo Li : Lock S) : Exp := hl(
  let d := ref(#0);
  let lki := &Li.newlock #();
  let c := ref(&skip);
  let lko := &Lo.newlock #();
  &Lo.acquire lko;
  c ← (rec tick _ :=
    &Lo.acquire lko; &Li.acquire lki; d ← #1 + !d; &Li.release lki; c ← tick; &Lo.release lko);
  &Lo.release lko;
  fork(&(call Lo) c lko);
  &(call Lo) c lko;
  &Li.acquire lki;
  let n := !d;
  &Li.release lki;
  n)

/-! ## The resources of the locks -/

/-- The claim of a callback: the call `f #()` runs, with the postcondition `True`. -/
abbrev runs (f : Val) : S.Claim :=
  S.callClaim ⊤ hl(&f #()) fun _ => code(True)

/-- The resource of the inner lock: the counter `d` holds a natural number. -/
abbrev counterCode (d : Loc) : S.Code :=
  code(∃ n : Int, d ↦ hl_val(#n) ∗ ⌜0 ≤ n⌝)

/-- The resource of the outer lock: the cell `c` holds a callback with its claim, and the inner
lock `lki` protects the counter `d`. -/
abbrev cellCode (Li : Lock S) (lki : Val) (c d : Loc) : S.Code :=
  code(∃ f : Val, c ↦ f ∗ □ known(runs f) ∗ ∃ γ : Li.name, Li.isLock γ lki (counterCode d))

/-! ## The specifications -/

theorem skip_known : ⊢ known(runs (S := S) skip) := by
  refine Sig.known_intro_pure_step fun _ _ => ?_
  iintro -
  wp_pures
  itrivial

theorem tick_known (Lo Li : Lock S) (γo : Lo.name) (lko lki : Val) (c d : Loc) :
    Lo.isLock γo lko (cellCode Li lki c d) ⊢ known(runs (tick Lo Li lko lki c d)) := by
  refine Sig.known_cofix_pure_step fun G _ hself => ?_
  iintro #Hlko
  wp_apply Lo.acquire_spec $$ Hlko with ⟨Hγo, %f, Hc, -, %γi, #Hlki⟩
  wp_smart_apply Li.acquire_spec $$ Hlki with ⟨Hγi, %n, Hd, %hn⟩
  wp_load
  wp_store
  wp_smart_apply Li.release_spec $$ [$Hlki $Hγi Hd] with -
  · iexists 1 + n
    iframe Hd
    ipureintro; omega
  wp_store
  wp_smart_apply Lo.release_spec $$ [$Hlko $Hγo Hc] with -
  · iexists tick Lo Li lko lki c d
    iframe Hc Hlki
    iapply hself $$ Hlko
  itrivial

theorem call_spec (Lo Li : Lock S) {G : S.Know} (γo : Lo.name) (lko lki : Val) (c d : Loc) :
    {{ Lo.isLock γo lko (cellCode Li lki c d) }} hl(&(call Lo) #c &lko) @ G ; ⊤
    {{ v, RET v; True }} := by
  wp_start
  iintro %Φ #Hlko HΦ
  wp_rec
  wp_smart_apply Lo.acquire_spec $$ Hlko with ⟨Hγo, %f, Hc, #Hf, #Hlki⟩
  wp_load
  wp_smart_apply Lo.release_spec $$ [$Hlko $Hγo Hc] with -
  · iexists f
    iframe Hc Hf Hlki
  wp_smart_apply Sig.known_wp $$ Hf HΦ

theorem ticks_spec (Lo Li : Lock S) {G : S.Know} [S.Generated G] :
    {{ emp }} (ticks S Lo Li) @ G ; ⊤ {{ v, RET v; ⌜∃ n : Int, v = hl_val(#n) ∧ 0 ≤ n⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold ticks
  wp_alloc d with Hd
  wp_smart_apply Li.newlock_spec (counterCode d) $$ [Hd] with %lki %γi #Hlki
  · iexists 0
    iframe Hd
    ipureintro; omega
  wp_alloc c with Hc
  wp_smart_apply Lo.newlock_spec (cellCode Li lki c d) $$ [Hc] with %lko %γo #Hlko
  · iexists skip
    iframe Hc Hlki
    iapply skip_known
  wp_smart_apply Lo.acquire_spec $$ Hlko with ⟨Hγo, %f, Hc, -⟩
  wp_store
  wp_smart_apply Lo.release_spec $$ [$Hlko $Hγo Hc] with -
  · iexists tick Lo Li lko lki c d
    iframe Hc Hlki
    iapply tick_known $$ Hlko
  wp_pures
  wp_fork
  · wp_apply call_spec $$ Hlko with %_ -
    itrivial
  wp_smart_apply call_spec $$ Hlko with %_ -
  wp_smart_apply Li.acquire_spec $$ Hlki with ⟨Hγi, %n, Hd, %hn⟩
  wp_load
  wp_smart_apply Li.release_spec $$ [$Hlki $Hγi Hd] with -
  · iexists n
    iframe Hd %hn
  wp_pures
  iapply HΦ
  ipureintro
  exact ⟨n, rfl, hn⟩

/-! ## Closed at the spin lock outside and the ticket lock inside -/

theorem ticks_adequate (σ : State) :
    Adequate (ticks twoLockSig HeapLang.SpinLock.instLock HeapLang.TicketLock.instLock) σ
      (fun v => ∃ n : Int, v = hl_val(#n) ∧ 0 ≤ n) :=
  Sig.triple_adequacy (ticks_spec _ _) σ

end Examples.LockedCallback
end NoStepIndex

end
