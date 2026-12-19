module

public import NoStepIndex.Examples.TwoLocks

/-! # A callback under a lock that holds a lock

An outer lock `lko` protects a cell `c` that holds a callback, with the known claim that it runs,
and the handle of an inner lock `lki`, which protects a counter `d`: the resource of the outer
lock is `code(∃ f, c ↦ f ∗ □ known(runs f) ∗ ∃ γ, Li.isLock γ lki (counterCode d))`
(`cellCode`).
The callback `tick` takes the outer lock, takes the inner lock whose handle it finds there, adds
one to the counter, gives the inner lock back, puts itself back in the cell and gives the outer
lock back. A caller (`call`) takes the outer lock, reads the callback, gives the lock back and
calls the callback. A program registers `tick`, calls the cell's callback in two threads, and reads
the counter under the inner lock (`ticks`): at every generated knowledge it returns a natural
number (`ticks_spec`), from every state (`ticks_adequate`), with the spin lock outside and the
ticket lock inside.

The invariant of the outer lock is nested and impredicative at once: its body stores the handle of
the inner lock, by its code (`Lock.isLock_hasCode`), and the claim of a program whose proof takes
the outer lock, so opens that same invariant, then the inner one stored in it, and puts the claim
of the program back (`tick_known`): the claim is known by coinduction, from the outer lock's
handle alone, introduced by the β-step of `tick` at a knowledge that holds it
(`Sig.known_cofix_pure_step`).

Iris stores the weakest precondition of the callback in the lock's resource,
`∃ f, c ↦ f ∗ □ WP f #() {{ _, True }} ∗ ∃ γ, is_lock γ lki (∃ n, d ↦ #n ∗ ⌜0 ≤ n⌝)`, and proves
that of `tick` by Löb induction, `iLöb as "IH"`, the hypothesis `▷ □ WP tick #() {{ _, True }}`
stripped of its later by the β-step of `tick` and given back to the lock with the cell.
Here the resource stores the known claim of the callback, `□ known(runs f)`, since a weakest
precondition has no rank (`not_fits_fupd_top`), and the coinduction hypothesis of the claim
is the claim at the knowledge `G` of its proof, given back to the lock with the cell. The callers
run the claim they read at the knowledge of their weakest precondition (`Sig.known_wp`), where Iris
runs the weakest precondition it reads.

## Main statements
`tick_known`, `call_spec`, `ticks_spec`, `ticks_adequate` -/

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

/-- The callback over the outer lock `lko`, the inner lock `lki`, the cell `c` and the counter
`d`: under the outer lock, add one to the counter under the inner lock and put itself back in the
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

/-- `skip` runs: it returns after its β-step. -/
theorem skip_known : ⊢ known(runs (S := S) skip) := by
  refine Sig.known_intro_pure_step fun _ _ => ?_
  iintro -
  wp_pures
  itrivial

/-- `tick` runs, from the outer lock's handle alone: by its β-step at a knowledge `G` that holds
its claim, it takes the outer lock, takes the inner lock whose handle the outer lock gives, and
gives the outer lock back with itself and the claim of `G`. -/
theorem tick_known (Lo Li : Lock S) (γo : Lo.name) (lko lki : Val) (c d : Loc) :
    Lo.isLock γo lko (cellCode Li lki c d) ⊢ known(runs (tick Lo Li lko lki c d)) := by
  refine Sig.known_cofix_pure_step fun G _ hself => ?_
  iintro #Hlko
  wp_apply Lo.acquire_spec $$ Hlko with ⟨Hγo, %f, Hc, -, %γi, #Hlki⟩
  wp_pures
  wp_apply Li.acquire_spec $$ Hlki with ⟨Hγi, %n, Hd, %hn⟩
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_smart_apply Li.release_spec γi lki (counterCode d) $$ [Hγi Hd] with -
  · iframe Hlki Hγi
    iexists 1 + n
    iframe Hd
    ipureintro; omega
  wp_pures
  wp_store
  wp_smart_apply Lo.release_spec γo lko (cellCode Li lki c d) $$ [Hγo Hc] with -
  · iframe Hlko Hγo
    iexists tick Lo Li lko lki c d
    iframe Hc
    isplitr
    · imodintro
      iapply hself $$ Hlko
    · iexists γi
      iexact Hlki
  itrivial

/-- A caller runs the callback it reads, at every knowledge: the outer lock gives its claim. -/
theorem call_spec (Lo Li : Lock S) {G : S.Know} (γo : Lo.name) (lko lki : Val) (c d : Loc) :
    {{ Lo.isLock γo lko (cellCode Li lki c d) }} hl(&(call Lo) #c &lko) @ G ; ⊤
    {{ v, RET v; True }} := by
  wp_start
  iintro %Φ #Hlko HΦ
  unfold call
  wp_pures
  wp_apply Lo.acquire_spec $$ Hlko with ⟨Hγo, %f, Hc, #Hf, #Hlki⟩
  wp_load
  wp_smart_apply Lo.release_spec γo lko (cellCode Li lki c d) $$ [Hγo Hc Hlki] with -
  · iframe Hlko Hγo
    iexists f
    iframe Hc Hf Hlki
  wp_pures
  wp_apply Sig.known_wp $$ Hf with %_ -
  iapply HΦ
  itrivial

/-- The program returns a natural number, at every generated knowledge: `skip`, then `tick`, is
known to run when it is stored. -/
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
    iframe Hc
    isplitr
    · imodintro
      iapply skip_known
    · iexists γi
      iexact Hlki
  wp_pures
  wp_apply Lo.acquire_spec $$ Hlko with ⟨Hγo, %f, Hc, -⟩
  wp_pures
  wp_store
  ihave #Htick := tick_known Lo Li γo lko lki c d $$ Hlko
  wp_smart_apply Lo.release_spec γo lko (cellCode Li lki c d) $$ [Hγo Hc] with -
  · iframe Hlko Hγo
    iexists tick Lo Li lko lki c d
    iframe Hc
    isplitr
    · imodintro
      iexact Htick
    · iexists γi
      iexact Hlki
  wp_pures
  wp_fork
  · wp_apply call_spec Lo Li γo lko lki c d $$ Hlko with %_ -
    itrivial
  wp_pures
  wp_apply call_spec Lo Li γo lko lki c d $$ Hlko with %_ -
  wp_pures
  wp_apply Li.acquire_spec $$ Hlki with ⟨Hγi, %n, Hd, %hn⟩
  wp_pures
  wp_load
  wp_smart_apply Li.release_spec γi lki (counterCode d) $$ [Hγi Hd] with -
  · iframe Hlki Hγi
    iexists n
    iframe Hd %hn
  wp_pures
  iapply HΦ
  ipureintro
  exact ⟨n, rfl, hn⟩

/-! ## Closed at the spin lock outside and the ticket lock inside -/

/-- With the spin lock outside and the ticket lock inside, the program is safe from every state
and returns a natural number. -/
theorem ticks_adequate (σ : State) :
    Adequate (ticks twoLockSig HeapLang.SpinLock.instLock HeapLang.TicketLock.instLock) σ
      (fun v => ∃ n : Int, v = hl_val(#n) ∧ 0 ≤ n) :=
  Sig.triple_adequacy (ticks_spec _ _) σ

end Examples.LockedCallback
end NoStepIndex

end
