module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import Iris.BI.Lib.Fractional

/-! # The interface of a reader-writer lock

Iris-Lean's interface of a reader-writer lock (`Iris.HeapLang.Lib.RwLock`): five programs, the
handle `isRwLock γ lk Φ`, the tokens `readerLocked γ q` and `writerLocked γ`, their laws and the
specifications. The lock protects a family of codes `Φ : Qp → S.Code`, of which a reader takes a
fraction `Φ q` and the writer the whole, `Φ 1`. Its meaning is fractional at every knowledge, as
the handle is used at every knowledge; `newlock_spec` asks it once, as Iris-Lean asks
`AsFractional` there. The tokens have the rank `0` where Iris-Lean asks them to be timeless, and
the handle has a code.

## Main statements
`RwLock` -/

@[expose] public section

namespace NoStepIndex
namespace HeapLang
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open Formula
open scoped Sig

/-- A reader-writer lock at the signature `S`: its programs, handle and tokens, their laws and
specifications. -/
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
