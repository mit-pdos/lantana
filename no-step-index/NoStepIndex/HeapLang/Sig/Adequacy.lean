module

public import NoStepIndex.HeapLang.Sig.Standard

/-! # Adequacy at a signature

A weakest precondition at what is known, at the full mask, with a pure postcondition `φ`, is
adequate for `φ` from every state (`Sig.wp_adequacy`), and a total weakest precondition at the full
mask, at any knowledge, terminates (`Sig.twpAt_total`); the forms `…_pointsTo` start from the
points-to of distinct allocated locations of the initial state. The partial forms are at what is
known only, which closes its calls (`Theory.wp_close`): at the knowledge where every claim holds,
every call runs.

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

theorem wp_adequacy_pointsTo {φ : Val → Prop} (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ.get? l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (DFrac.own 1) v) ⊢
      S.wp ⊤ e fun v => iprop(⌜φ v⌝)) :
    Adequate e σ φ :=
  pwp_adequacy_heap_pointsTo hnd hls (h.trans S.theory.wp_close)

theorem wp_adequacy {φ : Val → Prop} (h : ⊢ S.wp ⊤ e fun v => iprop(⌜φ v⌝)) (σ : State) :
    Adequate e σ φ :=
  pwp_adequacy_heap (σ := σ) (h.trans S.theory.wp_close)

/-! ## Total weakest preconditions -/

theorem twpAt_total_pointsTo {G : S.Know} {Φ : Val → S.iProp} (hnd : ls.Nodup)
    (hls : ∀ l ∈ ls, σ.get? l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (DFrac.own 1) v) ⊢
      S.twpAt G ⊤ e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twp_total_heap_pointsTo hnd hls h

theorem twpAt_total {G : S.Know} {Φ : Val → S.iProp} (h : ⊢ S.twpAt G ⊤ e Φ) (σ : State) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twp_total_heap h

theorem twp_total_pointsTo {Φ : Val → S.iProp} (hnd : ls.Nodup)
    (hls : ∀ l ∈ ls, σ.get? l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (DFrac.own 1) v) ⊢ S.twp ⊤ e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twpAt_total_pointsTo hnd hls h

theorem twp_total {Φ : Val → S.iProp} (h : ⊢ S.twp ⊤ e Φ) (σ : State) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twpAt_total h σ

end Sig

end NoStepIndex

end
