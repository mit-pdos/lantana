module

public import NoStepIndex.HeapLang.Sig.Standard

/-! # Adequacy at a signature

At every signature, from every state `σ`: a weakest precondition at the full mask with a pure
postcondition `φ`, at what is known (`Sig.wp_adequacy`) or at any knowledge against no call
(`Sig.wpAt_adequacy`), is adequate for `φ` from `σ`: no thread gets stuck and a value returned by
the main thread satisfies `φ`; a total weakest precondition at the full mask terminates from `σ`
(`Sig.twp_total`, `Sig.twpAt_total`). These are HeapLang's adequacy (`pwp_adequacy_heap`,
`twp_total_heap`, `HeapLang/Adequacy.lean`) under the bound of the signature, at the decoder of
the knowledge.

## Main statements
`Sig.wp_adequacy`, `Sig.twp_total` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val State)

namespace Sig
variable {S : Sig} {e : Exp}

/-- Adequacy at any knowledge, against no call: from every state, no thread gets stuck and a
returned value satisfies `φ`. -/
theorem wpAt_adequacy {G : S.Know} {φ : Val → Prop}
    (h : ⊢ S.wpAt G ∅ ⊤ e fun v => iprop(⌜φ v⌝)) (σ : State) : Adequate e σ φ :=
  pwp_adequacy_heap h

/-- Adequacy at what is known: from every state, no thread gets stuck and a returned value
satisfies `φ`. -/
theorem wp_adequacy {φ : Val → Prop} (h : ⊢ S.wp ⊤ e fun v => iprop(⌜φ v⌝)) (σ : State) :
    Adequate e σ φ :=
  pwp_adequacy_heap h

/-- Termination at any knowledge: from every state, the thread pool `[e]` is strongly
normalizing. -/
theorem twpAt_total {G : S.Know} {Φ : Val → S.iProp} (h : ⊢ S.twpAt G ⊤ e Φ) (σ : State) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twp_total_heap h

/-- Termination at what is known: from every state, the thread pool `[e]` is strongly
normalizing. -/
theorem twp_total {Φ : Val → S.iProp} (h : ⊢ S.twp ⊤ e Φ) (σ : State) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twp_total_heap h

end Sig

end NoStepIndex

end
