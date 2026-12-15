module

public import NoStepIndex.Examples.ProgramLogic.Formula.World

/-! # Closing a licence asks less than including it above

A family of two claims over the formula world: a call that returns `#()`, with the postcondition
"the result is `#()`, or the other claim is known", and the value `#()` with a false
postcondition. The first is known and the second is not. The licence of what is known is closed
(`runSpec_closed`), but it is not included in the runs of the known claims at the top knowledge
(`not_runSpec_le`): the order on call specifications tests the postcondition at every result, and
at a result that the call never returns the postcondition at the top knowledge holds and the one
at what is known does not. So the hypothesis of `Claims.known_le_known` on the ambient
specification is stronger than closing it. A limit of `docs/two-foundations.md` §3.

Main statements: `runSpec_closed`, `not_runSpec_le` -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Knowledge.LinkBoundary
open Formula.World Iris Iris.BI Iris.ProofMode ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Exp Val State)
open HeapLangNotation Ordinals

/-- The call `(λ _, #()) #()`. -/
abbrev call : Exp := hl(v(λ _, #()) #())

/-- The claims: `true` is the call, with the postcondition "the result is `#()`, or `false` is
known"; `false` is the value `#()` with a false postcondition. -/
abbrev family : Claims Logic (IName Ordinal.{0}) (Label Ordinal.{0} Base GF U) Exp Val Bool where
  dec _ := claims.dec Formula.World.known
  mask _ := domain
  expr b := if b then call else hl(#())
  post G b v := if b then iprop(⌜v = hl_val(#())⌝ ∨ G false) else iprop(⌜False⌝)

/-- What is known of the family. -/
abbrev known : Bool → Logic := family.known domain ∅

theorem known_call : ⊢ known true := by
  refine Claims.known_of_plain (A := family) (c := true) fun G _ => ?_
  change ⊢ pwp domain _ ∅ ⊥ domain call (fun v => iprop(⌜v = hl_val(#())⌝ ∨ G false))
  refine Entails.trans ?_
    (gwp_pure_step (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial))
  refine Entails.trans ?_ (gwp_value (v := hl_val(#())))
  iintro -
  ileft
  ipureintro
  rfl

theorem not_known_unit : ¬(⊢ known false) := fun h =>
  fupd_soundness (S := domain) (d := claims.dec Formula.World.known) (φ := False)
    (show ✓ ((HeapCam.auth (heapOf default), unit) : Base) from ⟨HeapCam.auth_valid _, unit_valid⟩)
    (affine.trans (h.trans
      ((Claims.known_pwp (A := family) (c := false) (S := domain) (J := ∅)).trans
        (pwp_value_inv (v := hl_val(#()))))))

/-- The licence of what is known is closed. -/
theorem runSpec_closed (E : NSet (IName Ordinal.{0})) (e : Exp) (Q : Val → Logic) :
    pwp domain (claims.dec Formula.World.known) (family.runSpec known ∪ ∅) ⊥ E e Q ⊢
      pwp domain (claims.dec Formula.World.known) ∅ ⊥ E e Q :=
  Claims.Consistent.pwp_close (A := family) (G := known) (J := ∅)
    (Lattice.known_consistent (V := family.valid domain ∅))

/-- The licence of what is known is not included in the runs of the known claims at every global
knowledge: at the top knowledge a run of `true` would give `known false` at the result `#0`. -/
theorem not_runSpec_le : ¬∀ G, family.Global domain ∅ G →
    family.runSpec known ≤ CallSpec.family known (family.runOne G) ∪ ∅ := by
  intro h
  have top : family.Global domain ∅ fun _ => iprop(True) :=
    show Lattice.Generated (family.valid domain ∅) (fun _ => iprop(True)) from
      Lattice.pi_top_eq (PROP := Logic) (A := Bool) ▸ Lattice.generated_top
  have hle := h _ top (fun _ => iprop(True)) domain call (family.post known true)
  rw [Claims.runSpec_spec] at hle
  have run : ⊢ (family.runSpec known).spec (fun _ => iprop(True)) domain call
      (family.post known true) := by
    rw [Claims.runSpec_spec]
    iexists true
    isplitl []
    · iapply known_call
    isplitr
    · ipureintro; exact ⟨rfl, NSet.Subset.refl _, rfl⟩
    iintro %v Hv
    iexact Hv
  rw [Claims.runSpec_spec] at run
  have got := run.trans hle
  change ⊢ iprop((CallSpec.family known (family.runOne fun _ => iprop(True))).spec
    (fun _ => iprop(True)) domain call (family.post known true) ∨ False) at got
  rw [Claims.family_runOne_spec] at got
  refine not_known_unit (got.trans ?_)
  iintro (⟨%c, -, %hc, HQ⟩ | H)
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

end Knowledge.LinkBoundary
end NoStepIndex

end
