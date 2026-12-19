module

public import NoStepIndex.HeapLang.Lib.RwSpinLock
public import NoStepIndex.HeapLang.Lib.Par
public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Sig.Standard

/-! # A client of a reader-writer lock

A client of the interface of a reader-writer lock (`HeapLang/Lib/RwLock.lean`), at a signature
`S` with a lock `[L : RwLock S]`, whose triples it applies by `wp_apply`, and of parallel
composition (`HeapLang/Lib/Par.lean`). The lock protects a cell that holds an even number: the
fraction `q` of the family is `evenCell c q`, the code of `∃ n, c ↦{.own q} #n ∗ ⌜n % 2 = 0⌝`. A
forked thread is the writer, which adds `2` to the cell under the lock (`writer_spec`), and two
readers read it at once, each under a fraction of the lock (`reader_spec`); each reads an even
number (`rwClient_spec`).

The family is fractional at every knowledge, which `newlock_spec` asks: its meaning does not
depend on the knowledge, and two fractions of the cell agree on the number, so that they combine
(`icombine`, by the heap's instance `combineSepAs_pointsTo`). The client proves it once
(`evenCell_fractional`), as Iris-Lean has no instance for an existential; at a family with no
existential, as `fun q => c ↦{.own q} #0`, instance search finds it from the heap's
`pointsTo_fractional`.

The client is closed at the spin lock (`RwSpinLock.instRwLock`), at the standard signature with
the tokens of the threads and the readers' fractions of the lock (`rwLockSig`), and is adequate
from every state.

## Main statements
`evenCell_fractional`, `reader_spec`, `writer_spec`, `rwClient_spec`, `rwClient_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.RwLockClient
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig
open HeapLang (RwLock)
open HeapLang.Par

variable {S : Sig}

/-- The fraction `q` of the cell `c`, which holds an even number. -/
abbrev evenCell (c : Loc) (q : Qp) : S.Code :=
  code(∃ n : Int, c ↦{.own q} hl_val(#n) ∗ ⌜n % 2 = 0⌝)

/-- The fractions of a cell that holds an even number are fractional. -/
instance evenCell_fractional (c : Loc) :
    Fractional fun q => iprop(∃ n : Int, c ↦{.own q} hl_val(#n) ∗ ⌜n % 2 = 0⌝ : S.iProp) where
  fractional p q := by
    constructor
    · iintro ⟨%n, Hc, %hn⟩
      icases Hc with ⟨Hc₁, Hc₂⟩
      isplitl [Hc₁]
      · iexists n
        iframe Hc₁ %hn
      · iexists n
        iframe Hc₂ %hn
    · iintro ⟨⟨%n, Hc₁, %hn⟩, ⟨%m, Hc₂, -⟩⟩
      icombine Hc₁ Hc₂ gives %h
      obtain ⟨-, h⟩ := h
      cases h
      icombine Hc₁ Hc₂ as Hc
      iexists n
      iframe Hc %hn

/-- A reader: take a fraction of the lock, read the cell, give the fraction back, and return what
it read. -/
def reader (S : Sig) [L : RwLock S] : Val :=
  hl_val(λ c lk, v(&L.acquireReader) lk; let n := !c; v(&L.releaseReader) lk; n)

/-- The writer: take the lock, add `2` to the cell, and give the lock back. -/
def writer (S : Sig) [L : RwLock S] : Val :=
  hl_val(λ c lk, v(&L.acquireWriter) lk; c ← !c + #2; v(&L.releaseWriter) lk)

/-- A cell at `0` protected by a reader-writer lock: a forked thread is the writer, and two readers
run in parallel, whose results the client returns. -/
def rwClient (S : Sig) [L : RwLock S] : Exp := hl(
  let c := ref(#0);
  let lk := v(&L.newlock) #();
  fork(v(&(writer S)) c lk);
  (v(&(reader S)) c lk ‖ v(&(reader S)) c lk))

section Specs

variable [L : RwLock S]

/-- A reader returns an even number. -/
theorem reader_spec (γ : L.name) (lk : Val) (c : Loc) :
    {{ L.isRwLock γ lk (evenCell c) }} hl(v(&(reader S)) #c v(&lk))
    {{ (n : Int), RET hl_val(#n); ⌜n % 2 = 0⌝ }} := by
  wp_start
  iintro %Φ #Hlk HΦ
  unfold reader
  wp_smart_apply L.acquireReader_spec $$ Hlk with %q ⟨Hγ, %n, Hc, %hn⟩
  wp_pures
  wp_load
  wp_smart_apply L.releaseReader_spec γ lk (evenCell c) q $$ [Hγ Hc]
  · iframe Hlk Hγ
    iexists n
    iframe Hc %hn
  iintro -
  wp_pures
  iapply HΦ
  ipureintro; exact hn

/-- The writer keeps the cell even. -/
theorem writer_spec (γ : L.name) (lk : Val) (c : Loc) :
    {{ L.isRwLock γ lk (evenCell c) }} hl(v(&(writer S)) #c v(&lk))
    {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Φ #Hlk HΦ
  unfold writer
  wp_smart_apply L.acquireWriter_spec $$ Hlk with ⟨Hγ, %n, Hc, %hn⟩
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_smart_apply L.releaseWriter_spec γ lk (evenCell c) $$ [Hγ Hc]
  · iframe Hlk Hγ
    iexists n + 2
    iframe Hc
    ipureintro; omega
  iexact HΦ

variable [Component (GenMap TokenR) S.Base]

/-- The client returns two even numbers, at every knowledge. -/
theorem rwClient_spec :
    {{ emp }} (rwClient S)
    {{ v, RET v; ⌜∃ n₁ n₂ : Int, v = hl_val((#n₁, #n₂)) ∧ n₁ % 2 = 0 ∧ n₂ % 2 = 0⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold rwClient
  wp_alloc c with Hc
  wp_smart_apply L.newlock_spec (evenCell c) $$ [Hc]
  · iexists 0
    iframe Hc
    ipureintro; rfl
  iintro %lk %γ #Hlk
  wp_pures
  wp_fork
  · wp_apply writer_spec γ lk c $$ Hlk
    iintro -
    itrivial
  · wp_smart_apply wp_par (fun v => code(⌜∃ n : Int, v = hl_val(#n) ∧ n % 2 = 0⌝))
      (fun v => iprop(⌜∃ n : Int, v = hl_val(#n) ∧ n % 2 = 0⌝)) $$ [] with %v₁ %v₂ ⟨%h₁, %h₂⟩
    · isplitl
      · wp_apply reader_spec γ lk c $$ Hlk with %n %hn
        ipureintro; exact ⟨n, rfl, hn⟩
      · wp_apply reader_spec γ lk c $$ Hlk with %n %hn
        ipureintro; exact ⟨n, rfl, hn⟩
    iapply HΦ
    ipureintro
    obtain ⟨n₁, rfl, hn₁⟩ := h₁
    obtain ⟨n₂, rfl, hn₂⟩ := h₂
    exact ⟨n₁, n₂, rfl, hn₁, hn₂⟩

end Specs

/-! ## Closed at the spin lock -/

/-- The standard signature with the tokens of the threads and the readers' fractions of the spin
lock. -/
abbrev rwLockSig : Sig := heapSig (ExtRes := GenMap TokenR × GenMap HeapLang.RwSpinLock.RwSpinLockR)

/-- The reader-writer lock of `rwLockSig`: the spin lock. -/
instance : RwLock rwLockSig := HeapLang.RwSpinLock.instRwLock

/-- The client with the spin lock is safe from every state and returns two even numbers. -/
theorem rwClient_adequate (σ : State) :
    Adequate (rwClient rwLockSig) σ
      (fun v => ∃ n₁ n₂ : Int, v = hl_val((#n₁, #n₂)) ∧ n₁ % 2 = 0 ∧ n₂ % 2 = 0) :=
  Sig.triple_adequacy rwClient_spec σ

end Examples.RwLockClient
end NoStepIndex

end
