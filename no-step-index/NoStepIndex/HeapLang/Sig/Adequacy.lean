module

public import NoStepIndex.HeapLang.Sig.Standard

/-! # Adequacy at a signature

At every signature, from every state `σ`: a weakest precondition at what is known, at the full
mask, with a pure postcondition `φ`, is adequate for `φ` from `σ`: no thread gets stuck and a
value returned by the main thread satisfies `φ` (`Sig.wp_adequacy`); a total weakest precondition
at the full mask, at any knowledge, terminates from `σ` (`Sig.twpAt_total`, and at what is known
`Sig.twp_total`). The proof may be given the points-to assertions of a list of distinct allocated
locations of `σ` at their contents (`Sig.wp_adequacy_pointsTo`, `Sig.twpAt_total_pointsTo`,
`Sig.twp_total_pointsTo`).

The weakest precondition at what is known is against the calls at what is known, which what is
known closes (`Theory.wp_close`): it is the theory's, against no call, and adequacy is then
HeapLang's (`pwp_adequacy_heap_pointsTo`, `HeapLang/Adequacy.lean`) under the bound of the
signature, at the decoder at what is known. At another knowledge the calls need not be closed (at
the knowledge where every claim holds, every call runs), so the partial forms are at what is known
only. The total weakest precondition runs no claim, and its forms are HeapLang's
(`twp_total_heap_pointsTo`) at every knowledge. The forms at what is known from no assertion
close the case studies of `Examples/`, the partial one through the adequacy of a triple
(`Sig.triple_adequacy`, `HeapLang/Sig/Triple.lean`); the others are used in
`Tests/Interface/Adequacy.lean`.

## Main statements
`Sig.wp_adequacy_pointsTo`, `Sig.wp_adequacy`, `Sig.twpAt_total_pointsTo`, `Sig.twp_total` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)

namespace Sig
variable {S : Sig} {e : Exp} {σ : State} {ls : List Loc}

/-! ## Weakest preconditions -/

/-- Adequacy at what is known, with the points-to assertions of the distinct allocated locations
`ls` at their contents in `σ`: from `σ`, no thread gets stuck and a returned value satisfies
`φ`. -/
theorem wp_adequacy_pointsTo {φ : Val → Prop} (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ.get? l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (DFrac.own 1) v) ⊢
      S.wp ⊤ e fun v => iprop(⌜φ v⌝)) :
    Adequate e σ φ :=
  pwp_adequacy_heap_pointsTo hnd hls (h.trans S.theory.wp_close)

/-- Adequacy at what is known: from every state, no thread gets stuck and a returned value
satisfies `φ`. -/
theorem wp_adequacy {φ : Val → Prop} (h : ⊢ S.wp ⊤ e fun v => iprop(⌜φ v⌝)) (σ : State) :
    Adequate e σ φ :=
  pwp_adequacy_heap (σ := σ) (h.trans S.theory.wp_close)

/-! ## Total weakest preconditions -/

/-- Termination at any knowledge, with the points-to assertions of the distinct allocated
locations `ls` at their contents in `σ`: from `σ`, the thread pool `[e]` is strongly
normalizing. -/
theorem twpAt_total_pointsTo {G : S.Know} {Φ : Val → S.iProp} (hnd : ls.Nodup)
    (hls : ∀ l ∈ ls, σ.get? l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (DFrac.own 1) v) ⊢
      S.twpAt G ⊤ e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twp_total_heap_pointsTo hnd hls h

/-- Termination at any knowledge: from every state, the thread pool `[e]` is strongly
normalizing. -/
theorem twpAt_total {G : S.Know} {Φ : Val → S.iProp} (h : ⊢ S.twpAt G ⊤ e Φ) (σ : State) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twp_total_heap h

/-- Termination at what is known, with the points-to assertions of the distinct allocated
locations `ls` at their contents in `σ`. -/
theorem twp_total_pointsTo {Φ : Val → S.iProp} (hnd : ls.Nodup)
    (hls : ∀ l ∈ ls, σ.get? l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (DFrac.own 1) v) ⊢ S.twp ⊤ e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twpAt_total_pointsTo hnd hls h

/-- Termination at what is known: from every state, the thread pool `[e]` is strongly
normalizing. -/
theorem twp_total {Φ : Val → S.iProp} (h : ⊢ S.twp ⊤ e Φ) (σ : State) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twpAt_total h σ

end Sig

end NoStepIndex

end
