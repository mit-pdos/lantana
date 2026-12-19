module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import Iris.BI.Lib.Fractional

/-! # The interface of a reader-writer lock

Iris-Lean's interface of a reader-writer lock (`Iris.HeapLang.Lib.RwLock`) at a signature `S`:
five programs, the handle `isRwLock γ lk Φ` (the lock `lk`, of the ghost name `γ`, protects the
fractional family `Φ`), the token `readerLocked γ q` of a reader that holds the fraction `q`, the
token `writerLocked γ` of the writer, their laws, and the specifications of the programs as
triples. A client is written against the interface, `[L : RwLock S]`, and closed at an instance
(the spin lock of `HeapLang/Lib/RwSpinLock.lean`, `RwSpinLock.instRwLock`).

The protected family is a family of codes, `Φ : Qp → S.Code`, as the lock of
`HeapLang/Lib/Lock.lean` protects a code: a reader takes a fraction `Φ q` of it, the writer the
whole, `Φ 1`. The handle and the specifications take what each code means
(`[∀ q, (Φ q).Means (P q)]`, the meaning `P q G` at the knowledge `G`), and the specifications
name the knowledge of the weakest precondition: `{{ … }} e @ G ; ⊤ {{ … }}`.

The meaning is fractional at every knowledge, `[∀ G, Fractional (P · G)]`: Iris-Lean's class
`Fractional` at each knowledge, as the handle is used at every knowledge. It is asked once, by
`newlock_spec`, as Iris-Lean asks `[AsFractional P ioΦ Φ ioq 1]` there, and an implementation
keeps it in its handle, so that taking and giving back a fraction ask nothing more. Instance
search finds it for a client's family, as `fun q => l ↦{.own q} v`, from the heap's instance
(`pointsTo_fractional`). The first half of Iris-Lean's `AsFractional`, that the precondition
is `Φ 1`, is the meaning: the precondition of `newlock_spec` is `P 1 G`, what `Φ 1` means, in the
form the user wrote it.

Beside Iris-Lean's structure: the interface is a class at a signature, as `Lock` is; the ghost
state of a lock is asked by its instance, not given by a field `rwlockG`; the two tokens have the
rank `0` (`readerLocked_hasRank`, `writerLocked_hasRank`), so that a code stores them, where
Iris-Lean asks them to be timeless, as there is no later; the handle has a code
(`isRwLock_hasCode`), so that a code stores it, as an invariant of Iris-Lean holds any proposition.
There is no `isRwLock_iff` and no
`isRwLock_contractive`: the use of `isRwLock_iff` in Iris-Lean is the contractivity of `isRwLock`,
which has no counterpart without a step index.

## Main statements
`RwLock`, `RwLock.newlock_spec`, `RwLock.acquireReader_spec`, `RwLock.releaseReader_spec`,
`RwLock.acquireWriter_spec`, `RwLock.releaseWriter_spec` -/

@[expose] public section

namespace NoStepIndex
namespace HeapLang
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open Formula
open scoped Sig

/-- A reader-writer lock at the signature `S`: its programs, its handle and its tokens, their
laws and the specifications of the programs. -/
class RwLock (S : Sig) where
  /-- Make a lock. -/
  newlock : Val
  /-- Take a fraction of the lock as a reader, waiting until no writer holds it. -/
  acquireReader : Val
  /-- Give a fraction of the lock back as a reader. -/
  releaseReader : Val
  /-- Take the lock as the writer, waiting until it is free. -/
  acquireWriter : Val
  /-- Give the lock back as the writer. -/
  releaseWriter : Val
  /-- The ghost names of the locks. -/
  name : Type
  /-- The lock `lk`, of the name `γ`, protects the family of codes `Φ`, which means `P`. -/
  isRwLock (γ : name) (lk : Val) (Φ : Qp → S.Code) {P : Qp → S.Know → S.iProp}
    [∀ q, (Φ q).Means (P q)] : S.iProp
  /-- A reader holds the fraction `q` of the lock of the name `γ`. -/
  readerLocked (γ : name) (q : Qp) : S.iProp
  /-- The writer holds the lock of the name `γ`. -/
  writerLocked (γ : name) : S.iProp
  /-- The handle is persistent. -/
  isRwLock_persistent (γ : name) (lk : Val) (Φ : Qp → S.Code) {P : Qp → S.Know → S.iProp}
    [∀ q, (Φ q).Means (P q)] : Persistent (isRwLock γ lk Φ)
  /-- The handle has a code: a code stores it under its name. -/
  isRwLock_hasCode (γ : name) (lk : Val) (Φ : Qp → S.Code) {P : Qp → S.Know → S.iProp}
    [∀ q, (Φ q).Means (P q)] : HasCode S.level (isRwLock γ lk Φ)
  /-- The token of a reader has the rank `0`: a code stores it. -/
  readerLocked_hasRank (γ : name) (q : Qp) : HasRank (readerLocked γ q) Rank.zero
  /-- The token of the writer has the rank `0`: a code stores it. -/
  writerLocked_hasRank (γ : name) : HasRank (writerLocked γ) Rank.zero
  /-- The token of the writer is held once. -/
  writerLocked_exclusive (γ : name) : writerLocked γ ∗ writerLocked γ ⊢ False
  /-- The writer and a reader do not hold the lock at once. -/
  writerLocked_not_readerLocked (γ : name) (q : Qp) : writerLocked γ ∗ readerLocked γ q ⊢ False
  /-- Making a lock takes what the whole of a fractional family means and gives the handle. -/
  newlock_spec {G : S.Know} (Φ : Qp → S.Code) {P : Qp → S.Know → S.iProp}
    [∀ q, (Φ q).Means (P q)] [∀ G', Fractional (P · G')] :
    {{ P 1 G }} hl(&newlock #()) @ G ; ⊤ {{ lk γ, RET lk; isRwLock γ lk Φ }}
  /-- Taking a fraction of the lock as a reader gives its token and what the fraction means. -/
  acquireReader_spec {G : S.Know} (γ : name) (lk : Val) (Φ : Qp → S.Code)
    {P : Qp → S.Know → S.iProp} [∀ q, (Φ q).Means (P q)] :
    {{ isRwLock γ lk Φ }} hl(&acquireReader &lk) @ G ; ⊤
    {{ (q : Qp), RET hl_val(#()); readerLocked γ q ∗ P q G }}
  /-- Giving a fraction of the lock back as a reader takes its token and what it means. -/
  releaseReader_spec {G : S.Know} (γ : name) (lk : Val) (Φ : Qp → S.Code) (q : Qp)
    {P : Qp → S.Know → S.iProp} [∀ q, (Φ q).Means (P q)] :
    {{ isRwLock γ lk Φ ∗ readerLocked γ q ∗ P q G }} hl(&releaseReader &lk) @ G ; ⊤
    {{ RET hl_val(#()); True }}
  /-- Taking the lock as the writer gives its token and what the whole family means. -/
  acquireWriter_spec {G : S.Know} (γ : name) (lk : Val) (Φ : Qp → S.Code)
    {P : Qp → S.Know → S.iProp} [∀ q, (Φ q).Means (P q)] :
    {{ isRwLock γ lk Φ }} hl(&acquireWriter &lk) @ G ; ⊤
    {{ RET hl_val(#()); writerLocked γ ∗ P 1 G }}
  /-- Giving the lock back as the writer takes its token and what the whole family means. -/
  releaseWriter_spec {G : S.Know} (γ : name) (lk : Val) (Φ : Qp → S.Code)
    {P : Qp → S.Know → S.iProp} [∀ q, (Φ q).Means (P q)] :
    {{ isRwLock γ lk Φ ∗ writerLocked γ ∗ P 1 G }} hl(&releaseWriter &lk) @ G ; ⊤
    {{ RET hl_val(#()); True }}

attribute [instance_reducible] RwLock.isRwLock_hasCode
attribute [instance] RwLock.isRwLock_persistent RwLock.isRwLock_hasCode RwLock.readerLocked_hasRank
  RwLock.writerLocked_hasRank

end HeapLang
end NoStepIndex

end
