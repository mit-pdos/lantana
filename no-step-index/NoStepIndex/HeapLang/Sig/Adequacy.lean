module

public import NoStepIndex.HeapLang.Sig.Standard

/-! # Adequacy at a signature

At every signature, from every state `σ`: a weakest precondition at the full mask with a pure
postcondition `φ`, at a knowledge against no call (`Sig.wpAt_adequacy`) or at what is known
(`Sig.wp_adequacy`), is adequate for `φ` from `σ`: no thread gets stuck and a value returned by
the main thread satisfies `φ`; a total weakest precondition at the full mask terminates from `σ`
(`Sig.twpAt_total`, `Sig.twp_total`). The proof may be given the points-to assertions of a list
of distinct allocated locations of `σ` at their contents (`Sig.wpAt_adequacy_pointsTo`,
`Sig.twpAt_total_pointsTo`, and at what is known). These are HeapLang's adequacy
(`pwp_adequacy_heap_pointsTo`, `twp_total_heap_pointsTo`, `HeapLang/Adequacy.lean`) under the
bound of the signature, at the decoder of the knowledge; each form at what is known is the form
at the knowledge `S.known`. Each form is used in `Examples/Sig/Adequacy.lean`.

## Main statements
`Sig.wpAt_adequacy_pointsTo`, `Sig.wp_adequacy`, `Sig.twpAt_total_pointsTo`, `Sig.twp_total` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)

namespace Sig
variable {S : Sig} {e : Exp} {σ : State} {ls : List Loc}

/-! ## Weakest preconditions -/

/-- Adequacy at any knowledge, against no call, with the points-to assertions of the distinct
allocated locations `ls` at their contents in `σ`: from `σ`, no thread gets stuck and a returned
value satisfies `φ`. -/
theorem wpAt_adequacy_pointsTo {G : S.Know} {φ : Val → Prop} (hnd : ls.Nodup)
    (hls : ∀ l ∈ ls, heapOf σ l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜heapOf σ l = some v⌝ ∗ pointsTo l v) ⊢
      S.wpAt G ⊤ e fun v => iprop(⌜φ v⌝)) :
    Adequate e σ φ :=
  pwp_adequacy_heap_pointsTo hnd hls h

/-- Adequacy at any knowledge, against no call: from every state, no thread gets stuck and a
returned value satisfies `φ`. -/
theorem wpAt_adequacy {G : S.Know} {φ : Val → Prop} (h : ⊢ S.wpAt G ⊤ e fun v => iprop(⌜φ v⌝))
    (σ : State) : Adequate e σ φ :=
  pwp_adequacy_heap h

/-- Adequacy at what is known, with the points-to assertions of the distinct allocated locations
`ls` at their contents in `σ`. -/
theorem wp_adequacy_pointsTo {φ : Val → Prop} (hnd : ls.Nodup) (hls : ∀ l ∈ ls, heapOf σ l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜heapOf σ l = some v⌝ ∗ pointsTo l v) ⊢
      S.wp ⊤ e fun v => iprop(⌜φ v⌝)) :
    Adequate e σ φ :=
  wpAt_adequacy_pointsTo hnd hls h

/-- Adequacy at what is known: from every state, no thread gets stuck and a returned value
satisfies `φ`. -/
theorem wp_adequacy {φ : Val → Prop} (h : ⊢ S.wp ⊤ e fun v => iprop(⌜φ v⌝)) (σ : State) :
    Adequate e σ φ :=
  wpAt_adequacy h σ

/-! ## Total weakest preconditions -/

/-- Termination at any knowledge, with the points-to assertions of the distinct allocated
locations `ls` at their contents in `σ`: from `σ`, the thread pool `[e]` is strongly
normalizing. -/
theorem twpAt_total_pointsTo {G : S.Know} {Φ : Val → S.iProp} (hnd : ls.Nodup)
    (hls : ∀ l ∈ ls, heapOf σ l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜heapOf σ l = some v⌝ ∗ pointsTo l v) ⊢ S.twpAt G ⊤ e Φ) :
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
    (hls : ∀ l ∈ ls, heapOf σ l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜heapOf σ l = some v⌝ ∗ pointsTo l v) ⊢ S.twp ⊤ e Φ) :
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
