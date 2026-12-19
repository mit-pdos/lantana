module

public import NoStepIndex.HeapLang.Lib.SpinLock
public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Sig.Standard

/-! # Two clients of a lock

Both clients are written against the interface of a lock (`HeapLang/Lib/Lock.lean`), at a
signature `S` with a lock `[L : Lock S]`, and apply its triples by `wp_apply`.

- The lock protects a proposition (`counterClient_spec`, a triple at every knowledge):
  `R := cellBody c`, a cell holding `0` or `1`; a forked thread stores `1` under the lock, the
  main thread reads under the lock.
- The lock protects a code that mentions the knowledge (`callbackClient_spec`, a triple at every
  generated knowledge `G`): a cell holding a callback `f` of which `G` holds that it runs,
  `known[G](runs f)`; a forked thread takes the callback it finds and runs it under the lock
  (`Sig.known_wp`), the main thread replaces it by another under the lock. Each callback is known
  to run by its pure step (`known_idle`, `known_alloc`, `Sig.known_intro_pure_step`), so `G`
  holds it (`Sig.known_le`).

Both are closed at the spin lock (`SpinLock.instLock`), at the standard signature with the tokens
(`lockSig`), and are adequate from every state.

## Main statements
`counterClient_spec`, `counterClient_adequate`, `callbackClient_spec`, `callbackClient_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.LockClient
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig
open HeapLang (Lock)

variable {S : Sig}

/-! ## A lock over a proposition -/

/-- The cell `c` holds `0` or `1`. -/
abbrev cellBody (c : Loc) : S.Code :=
  code(∃ n : Int, c ↦# n ∗ ⌜n = 0 ∨ n = 1⌝)

/-- A cell protected by a lock: a forked thread stores `1` into it, the main thread reads it. -/
def counterClient (S : Sig) [L : Lock S] : Exp := hl(
  let c := ref(#0);
  let lk := v(&L.newlock) #();
  fork(v(&L.acquire) lk; c ← #1; v(&L.release) lk);
  v(&L.acquire) lk;
  let n := !c;
  v(&L.release) lk;
  n)

/-- The client returns `0` or `1`, at every knowledge. -/
theorem counterClient_spec [L : Lock S] :
    {{ emp }} (counterClient S) {{ v, RET v; ⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold counterClient
  wp_alloc c with Hc
  wp_pures
  wp_apply L.newlock_spec (cellBody c) $$ [Hc]
  · iexists 0
    iframe Hc
    ipureintro; exact Or.inl rfl
  iintro %lk %γ #Hlk
  wp_pures
  wp_fork
  · -- The forked thread: take the lock, store `1`, give it back.
    wp_apply L.acquire_spec $$ Hlk with ⟨Hγ, %n, Hc, %_⟩
    wp_pures
    wp_store
    wp_pures
    wp_apply L.release_spec γ lk (cellBody c) $$ [Hγ Hc]
    · iframe Hlk Hγ
      iexists 1
      iframe Hc
      ipureintro; exact Or.inr rfl
    iintro -
    itrivial
  · -- The main thread: take the lock, read, give it back.
    wp_pures
    wp_apply L.acquire_spec $$ Hlk with ⟨Hγ, %n, Hc, %hn⟩
    wp_pures
    wp_load
    wp_pures
    wp_apply L.release_spec γ lk (cellBody c) $$ [Hγ Hc]
    · iframe Hlk Hγ
      iexists n
      iframe Hc %hn
    iintro -
    wp_pures
    iapply HΦ
    ipureintro
    rcases hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ## A lock over a stored program -/

/-- The claim that the callback `f` runs from the full mask. -/
abbrev runs (f : Val) : S.Claim :=
  S.callClaim ⊤ hl(v(&f) #()) fun _ => code(True)

/-- The body of the lock: the cell `c` holds a callback `f` of which it is known that it runs. -/
abbrev callbackCode (c : Loc) : S.Code :=
  code(∃ f : Val, c ↦ f ∗ known(runs f))

/-- A callback that does nothing. -/
def idle : Val := hl_val(λ _, #())

/-- A callback that allocates a cell. -/
def alloc : Val := hl_val(λ _, ref(#1))

/-- A callback stored in a cell protected by a lock: a forked thread takes the callback it finds,
puts back `idle` and runs the one it took, under the lock; the main thread replaces the callback
by `alloc`. -/
def callbackClient (S : Sig) [L : Lock S] : Exp := hl(
  let c := ref(v(&idle));
  let lk := v(&L.newlock) #();
  fork(v(&L.acquire) lk; let f := !c; c ← v(&idle); f #(); v(&L.release) lk);
  v(&L.acquire) lk;
  c ← v(&alloc);
  v(&L.release) lk)

/-- The callback `idle` runs: it returns after its pure step. -/
theorem known_idle : ⊢ known(runs (S := S) idle) := by
  refine Sig.known_intro_pure_step fun _ _ => ?_
  iintro -
  wp_pures
  itrivial

/-- The callback `alloc` runs: after its pure step, it allocates. -/
theorem known_alloc : ⊢ known(runs (S := S) alloc) := by
  refine Sig.known_intro_pure_step fun _ _ => ?_
  iintro -
  wp_alloc _ with _
  itrivial

/-- The client is safe, at every generated knowledge: the forked thread runs the callback it
finds, of which the knowledge holds that it runs. -/
theorem callbackClient_spec [L : Lock S] {G : S.Know} [S.Generated G] :
    {{ emp }} (callbackClient S) @ G ; ⊤ {{ v, RET v; True }} := by
  wp_start
  iintro %Φ - HΦ
  unfold callbackClient
  wp_alloc c with Hc
  wp_pures
  wp_apply L.newlock_spec (callbackCode c) $$ [Hc]
  · iexists idle
    iframe Hc
    iapply Sig.known_le
    iapply known_idle
  iintro %lk %γ #Hlk
  wp_pures
  wp_fork
  · -- The forked thread: take the lock and the callback, put back `idle`, run the callback.
    wp_apply L.acquire_spec $$ Hlk with ⟨Hγ, %f, Hc, Hf⟩
    wp_pures
    wp_load
    wp_pures
    wp_store
    wp_pures
    wp_apply Sig.known_wp $$ Hf
    iintro %_ -
    wp_pures
    wp_apply L.release_spec γ lk (callbackCode c) $$ [Hγ Hc]
    · iframe Hlk Hγ
      iexists idle
      iframe Hc
      iapply Sig.known_le
      iapply known_idle
    iintro -
    itrivial
  · -- The main thread: take the lock, store another callback, give the lock back.
    wp_pures
    wp_apply L.acquire_spec $$ Hlk with ⟨Hγ, %f, Hc, -⟩
    wp_pures
    wp_store
    wp_pures
    wp_apply L.release_spec γ lk (callbackCode c) $$ [Hγ Hc]
    · iframe Hlk Hγ
      iexists alloc
      iframe Hc
      iapply Sig.known_le
      iapply known_alloc
    iintro -
    iapply HΦ
    itrivial

/-! ## Closed at the spin lock -/

/-- The standard signature with the tokens of the spin lock. -/
abbrev lockSig : Sig := heapSig (ExtRes := GenMap TokenR)

/-- The lock of `lockSig`: the spin lock. -/
instance : Lock lockSig := HeapLang.SpinLock.instLock

/-- The client with the spin lock is safe from every state and returns `0` or `1`. -/
theorem counterClient_adequate (σ : State) :
    Adequate (counterClient lockSig) σ (fun v => v = hl_val(#0) ∨ v = hl_val(#1)) :=
  Sig.triple_adequacy counterClient_spec σ

/-- The client with the spin lock is safe from every state. -/
theorem callbackClient_adequate (σ : State) :
    Adequate (callbackClient lockSig) σ (fun _ => True) :=
  Sig.triple_adequacy callbackClient_spec σ

end Examples.LockClient
end NoStepIndex

end
