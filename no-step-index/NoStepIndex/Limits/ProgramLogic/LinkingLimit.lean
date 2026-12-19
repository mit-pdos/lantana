module

public import NoStepIndex.ProgramLogic.Knowledge.Positions
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy

/-! # Closing a licence asks less than including it above

A family of two claims at the world with native labels only: a call that returns `#()`, with the
postcondition "the result is `#()`, or the other claim is known", and the value `#()` with a false
postcondition. The first is known and the second is not. The licence of what is known is closed
(`licence_closed`), but it is not included in the runs of the known claims at the top knowledge
(`not_licence_le`): the order on call specifications tests the postcondition at every result, and
at a result that the call never returns the postcondition at the top knowledge holds and the one
at what is known does not. So the hypothesis of `Claims.known_le_known` on the ambient
specification is stronger than closing it. A limit of `docs/two-foundations.md` §3.

Main statements: `licence_closed`, `not_licence_le`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Limits.ProgramLogic.LinkingLimit
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Exp Val State)
open HeapLangNotation Ordinals

/-- The propositions: the tower at the ordinal ranks, with native labels only. -/
abbrev WProp : Type 1 := iProp (HeapBase Unit) (Over NativeOnly RegF)

/-- The call `(λ _, #()) #()`. -/
abbrev call : Exp := hl(v(λ _, #()) #())

/-- The claims, at the full mask and with no precondition: `true` is the call, with the
postcondition "the result is `#()`, or `false` is known"; `false` is the value `#()` with a false
postcondition. -/
abbrev family : Claims (HeapBase Unit) (Over NativeOnly RegF) NativeOnly Exp Val Bool where
  dec _ := dec nativeOnlyInterp
  mask _ := NSet.univ
  expr c := if c then call else hl(#())
  pre _ _ := iprop(True)
  post G c v := if c then iprop(⌜v = hl_val(#())⌝ ∨ G false) else iprop(⌜False⌝)

/-- What is known of the family, under the top. -/
abbrev known : Bool → WProp := family.known ⊤ ∅

theorem known_call : ⊢ known true := by
  refine Claims.known_of_plain (A := family) (c := true) fun G _ => entails_wand ?_
  change iprop(True) ⊢ pwp ⊤ _ ∅ ⊥ NSet.univ call (fun v => iprop(⌜v = hl_val(#())⌝ ∨ G false))
  refine Entails.trans ?_
    (gwp_pure_step purePrimStep_beta)
  refine Entails.trans ?_ (gwp_value (v := hl_val(#())))
  iintro -
  ileft
  ipureintro
  rfl

theorem not_known_unit : ¬(⊢ known false) := fun h =>
  (pwp_adequacy_heap (σ := default)
    (h.trans <| (Claims.known_plain (A := family) (c := false)).trans <|
      sep_true_mpr.trans wand_elim_left)).result
    (v := hl_val(#())) (es' := []) .refl

/-- The licence of what is known is closed. -/
theorem licence_closed (E : NSet Name) (e : Exp) (Φ : Val → WProp) :
    pwp ⊤ (dec nativeOnlyInterp) (family.licence known ∪ ∅) ⊥ E e Φ ⊢
      pwp ⊤ (dec nativeOnlyInterp) ∅ ⊥ E e Φ :=
  Claims.Consistent.pwp_close (A := family) (G := known) (J := ∅)
    (Lattice.known_consistent (V := family.valid ⊤ ∅))

/-- The licence of what is known is not included in the runs of the known claims at every
generated knowledge: at the top knowledge a run of `true` would give `known false` at the result
`#0`. -/
theorem not_licence_le : ¬∀ G, family.Generated ⊤ ∅ G →
    family.licence known ≤ CallSpec.family known (family.runOne G) ∪ ∅ := by
  intro h
  have top : family.Generated ⊤ ∅ fun _ => iprop(True) := Lattice.generated_true
  have hle := h _ top (fun _ => iprop(True)) NSet.univ call (family.post known true)
  rw [Claims.licence_spec] at hle
  have run : ⊢ (family.licence known).spec (fun _ => iprop(True)) NSet.univ call
      (family.post known true) := by
    rw [Claims.licence_spec]
    iexists true
    isplitl []
    · iapply known_call
    isplitr
    · ipureintro; exact ⟨rfl, subset_refl, rfl⟩
    isplitr
    · itrivial
    iintro %v Hv
    iexact Hv
  rw [Claims.licence_spec] at run
  have got := run.trans hle
  rw [CallSpec.union_spec, CallSpec.empty_spec] at got
  rw [Claims.family_runOne_spec] at got
  refine not_known_unit (got.trans ?_)
  iintro (⟨%c, -, %hc, -, HQ⟩ | H)
  · cases c with
    | false => have he : hl(#()) = call := hc.1; cases he
    | true =>
      have post :
          (∀ v : Val, family.post (fun _ => iprop(True)) true v -∗ family.post known true v) ⊢
            iprop(⌜hl_val(#0) = hl_val(#())⌝ ∨ known false) :=
        show (∀ v : Val, (⌜v = hl_val(#())⌝ ∨ True) -∗ (⌜v = hl_val(#())⌝ ∨ known false)) ⊢ _ by
          iintro H
          iapply H $$ %hl_val(#0)
          iright
          itrivial
      ihave Hres := post $$ HQ
      icases Hres with (%e | Hf)
      · cases e
      · iexact Hf
  · icases H with ⟨⟩

end Limits.ProgramLogic.LinkingLimit
end NoStepIndex

end
