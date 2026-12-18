module

public import NoStepIndex.Examples.Sig.SpinLock

/-! # Two clients of the spin lock, at every signature

Both clients are at a variable signature `S`, with no other binder, and use the rules of
`Examples/Sig/SpinLock.lean` at what is known, `G := S.known`.

- The lock protects a proposition (`counterClient_wp`): `R := ↑(cellBody c)`, a cell holding `0`
  or `1`; a forked thread stores `1` under the lock, the main thread reads under the lock. Taking
  the lock gives `cellBody c`.
- The lock protects a code that mentions what is known (`callbackClient_wp`): a cell holding a
  callback `f` of which it is known that it runs (`Code.ofClaim`, the ask of the call claim of
  `f #()`); a forked thread takes the callback it finds and runs it under the lock, the main
  thread replaces it by another under the lock. Taking the lock gives
  `∃ f, c ↦ f ∗ S.known (runs f)`, which runs the stored program (`Theory.known_wp_wand`); the
  callbacks are known by their plain weakest preconditions at every generated knowledge
  (`Theory.known_of_plain`).

Both are adequate from every state at every signature.

## Main statements
`counterClient_wp`, `callbackClient_wp` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Sig.LockClients
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open SpinLock

variable {S : Sig}

/-! ## A lock over a proposition -/

/-- The namespace of the lock. -/
abbrev lockN : Namespace := nroot.@"lock"

/-- The cell `c` holds `0` or `1`. -/
abbrev cellBody (c : Loc) : S.iProp :=
  iprop(∃ n : Int, c ↦# n ∗ ⌜n = 0 ∨ n = 1⌝)

/-- A cell protected by a lock: a forked thread stores `1` into it, the main thread reads it. -/
def counterClient : Exp := hl(
  let c := ref(#0);
  let lk := v(&newLock) #();
  fork(v(&acquire) lk; c ← #1; v(&release) lk);
  v(&acquire) lk;
  let n := !c;
  v(&release) lk;
  n)

/-- At every signature, the client returns `0` or `1`. -/
theorem counterClient_wp :
    ⊢ S.wp ⊤ counterClient (fun v => iprop(⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝)) := by
  unfold counterClient
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply newLock_spec lockN ↑(cellBody (S := S) c) $$ [Hc]
  · iexists 0
    iframe Hc
    ipureintro; exact Or.inl rfl
  iintro %lk #Hlk
  hl_pures
  hl_bind
  iapply gwp_fork
  · -- The forked thread: take the lock, store `1`, give it back.
    hl_bind
    iapply acquire_spec $$ Hlk
    iintro ⟨%n, Hc, %_⟩
    hl_pures
    hl_bind
    iapply gwp_store $$ Hc
    iintro Hc
    hl_pures
    iapply release_spec $$ Hlk [Hc]
    · iexists 1
      iframe Hc
      ipureintro; exact Or.inr rfl
    itrivial
  · -- The main thread: take the lock, read, give it back.
    hl_pures
    hl_bind
    iapply acquire_spec $$ Hlk
    iintro ⟨%n, Hc, %hn⟩
    hl_pures
    hl_bind
    iapply gwp_load $$ Hc
    iintro Hc
    hl_pures
    hl_bind
    iapply release_spec $$ Hlk [Hc]
    · iexists n
      iframe Hc %hn
    hl_pures
    hl_value
    ipureintro
    rcases hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- At every signature, the client is safe from every state and returns `0` or `1`. -/
theorem counterClient_adequate (S : Sig) (σ : State) :
    Adequate counterClient σ (fun v => v = hl_val(#0) ∨ v = hl_val(#1)) :=
  Sig.wp_adequacy (counterClient_wp (S := S)) σ

/-! ## A lock over a stored program -/

/-- The claim that the callback `f` runs from the full mask. -/
abbrev runs (f : Val) : S.Claim :=
  Claim.inject (Code.callClaim (L := S.level) ⊤ hl(v(&f) #()) fun _ : Val => Code.pure True)

/-- The body of the lock: the cell `c` holds a callback `f` of which it is known that it runs. -/
abbrev callbackCode (c : Loc) : S.Code :=
  Code.existsData.{0} fun f : Val => Code.sep (↑(c ↦ f : S.iProp)) (Code.ofClaim (runs f))

/-- A callback that does nothing. -/
def idle : Val := hl_val(λ _, #())

/-- A callback that allocates a cell. -/
def alloc : Val := hl_val(λ _, ref(#1))

/-- A callback stored in a cell protected by a lock: a forked thread takes the callback it finds,
puts back `idle` and runs the one it took, under the lock; the main thread replaces the callback
by `alloc`. -/
def callbackClient : Exp := hl(
  let c := ref(v(&idle));
  let lk := v(&newLock) #();
  fork(v(&acquire) lk; let f := !c; c ← v(&idle); f #(); v(&release) lk);
  v(&acquire) lk;
  c ← v(&alloc);
  v(&release) lk)

/-- The callback `idle` runs. -/
theorem known_idle : ⊢ S.known (runs idle) :=
  S.theory.known_of_plain fun _ _ => by
    iintro -
    unfold idle
    hl_rec
    hl_value
    ipureintro; trivial

/-- The callback `alloc` runs. -/
theorem known_alloc : ⊢ S.known (runs alloc) :=
  S.theory.known_of_plain fun _ _ => by
    iintro -
    unfold alloc
    hl_rec
    iapply gwp_alloc
    iintro %_ _
    ipureintro; trivial

/-- At every signature, the client is safe: the forked thread runs the callback it finds, of
which it is known that it runs. -/
theorem callbackClient_wp : ⊢ S.wp ⊤ callbackClient (fun _ => iprop(True)) := by
  unfold callbackClient
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply newLock_spec lockN (callbackCode (S := S) c) $$ [Hc]
  · iexists idle
    iframe Hc
    iapply known_idle
  iintro %lk #Hlk
  hl_pures
  hl_bind
  iapply gwp_fork
  · -- The forked thread: take the lock and the callback, put back `idle`, run the callback.
    hl_bind
    iapply acquire_spec $$ Hlk
    iintro ⟨%f, Hc, Hf⟩
    hl_pures
    hl_bind
    iapply gwp_load $$ Hc
    iintro Hc
    hl_pures
    hl_bind
    iapply gwp_store $$ Hc
    iintro Hc
    hl_pures
    hl_bind
    iapply S.theory.known_wp_wand
    iframe Hf
    iintro %_ -
    hl_pures
    iapply release_spec $$ Hlk [Hc]
    · iexists idle
      iframe Hc
      iapply known_idle
    itrivial
  · -- The main thread: take the lock, store another callback, give the lock back.
    hl_pures
    hl_bind
    iapply acquire_spec $$ Hlk
    iintro ⟨%f, Hc, -⟩
    hl_pures
    hl_bind
    iapply gwp_store $$ Hc
    iintro Hc
    hl_pures
    iapply release_spec $$ Hlk [Hc]
    · iexists alloc
      iframe Hc
      iapply known_alloc
    itrivial

/-- At every signature, the client is safe from every state. -/
theorem callbackClient_adequate (S : Sig) (σ : State) :
    Adequate callbackClient σ (fun _ => True) :=
  Sig.wp_adequacy (callbackClient_wp (S := S)) σ

end Examples.Sig.LockClients
end NoStepIndex

end
