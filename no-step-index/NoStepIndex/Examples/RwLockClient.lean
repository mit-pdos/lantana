module

public import NoStepIndex.HeapLang.Lib.RwSpinLock
public import NoStepIndex.HeapLang.Lib.Par
public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Sig.Standard

/-! # A client of a reader-writer lock

A writer adds `2` to a cell under a reader-writer lock while two readers read it in parallel, each
under a fraction of the lock; each reads an even number. The fraction `q` of the protected family
is `evenCell c q`, which the client proves fractional (`evenCell_fractional`), as Iris-Lean has no
instance for an existential: two fractions of the cell agree on the number. Closed at the spin
lock (`rwClient_adequate`). -/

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
  hl_val(λ c lk, &L.acquireReader lk; let n := !c; &L.releaseReader lk; n)

/-- The writer: take the lock, add `2` to the cell, and give the lock back. -/
def writer (S : Sig) [L : RwLock S] : Val :=
  hl_val(λ c lk, &L.acquireWriter lk; c ← !c + #2; &L.releaseWriter lk)

/-- A cell at `0` protected by a reader-writer lock: a forked thread is the writer, and two readers
run in parallel, whose results the client returns. -/
def rwClient (S : Sig) [L : RwLock S] : Exp := hl(
  let c := ref(#0);
  let lk := &L.newlock #();
  fork(&(writer S) c lk);
  (&(reader S) c lk ‖ &(reader S) c lk))

section Specs

variable [L : RwLock S]

theorem reader_spec (γ : L.name) (lk : Val) (c : Loc) :
    {{ L.isRwLock γ lk (evenCell c) }} hl(&(reader S) #c &lk)
    {{ (n : Int), RET hl_val(#n); ⌜n % 2 = 0⌝ }} := by
  wp_start
  iintro %Φ #Hlk HΦ
  wp_rec
  wp_smart_apply L.acquireReader_spec $$ Hlk with %q ⟨Hγ, %n, Hc, %hn⟩
  wp_load
  wp_smart_apply L.releaseReader_spec $$ [$Hlk $Hγ Hc] with -
  · iexists n
    iframe Hc %hn
  wp_pures
  iapply HΦ
  ipureintro; exact hn

theorem writer_spec (γ : L.name) (lk : Val) (c : Loc) :
    {{ L.isRwLock γ lk (evenCell c) }} hl(&(writer S) #c &lk)
    {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Φ #Hlk HΦ
  wp_rec
  wp_smart_apply L.acquireWriter_spec $$ Hlk with ⟨Hγ, %n, Hc, %hn⟩
  wp_load
  wp_store
  wp_smart_apply L.releaseWriter_spec $$ [$Hlk $Hγ Hc]
  · iexists n + 2
    iframe Hc
    ipureintro; omega
  iexact HΦ

variable [Component (GenMap TokenR) S.Base]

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
  · wp_apply writer_spec $$ Hlk with -
    itrivial
  · wp_smart_apply wp_par (fun v => code(⌜∃ n : Int, v = hl_val(#n) ∧ n % 2 = 0⌝))
      (fun v => iprop(⌜∃ n : Int, v = hl_val(#n) ∧ n % 2 = 0⌝)) $$ [] [] with %v₁ %v₂ ⟨%h₁, %h₂⟩
    · wp_apply reader_spec $$ Hlk with %n %hn
      ipureintro; exact ⟨n, rfl, hn⟩
    · wp_apply reader_spec $$ Hlk with %n %hn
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

instance : RwLock rwLockSig := HeapLang.RwSpinLock.instRwLock

theorem rwClient_adequate (σ : State) :
    Adequate (rwClient rwLockSig) σ
      (fun v => ∃ n₁ n₂ : Int, v = hl_val((#n₁, #n₂)) ∧ n₁ % 2 = 0 ∧ n₂ % 2 = 0) :=
  Sig.triple_adequacy rwClient_spec σ

end Examples.RwLockClient
end NoStepIndex

end
