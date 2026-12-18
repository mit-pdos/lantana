module

public import NoStepIndex.Examples.ProgramLogic.Knowledge.Reentrant

/-! # Without the guard, a library and its callback prove anything

The witness of a limit (`docs/two-foundations.md` §3): `Claims.valid_of_fupdLe` imports a
weakest precondition whose first step is against the ambient specification, after which its calls
may run the licence; without that guard the import is unsound. A lower library that is the call
`f #m` of its callback itself, in a family whose claim `m` is about the same call, makes every
claim known for every `f` (`known_of_unguarded`); at `f = #0` the call is stuck, which adequacy
refutes (`not_unguarded`).

Main statements: `known_of_unguarded`, `not_unguarded`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Knowledge.UnguardedImport
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Knowledge.Reentrant (callbackSpec)

universe u v

section Unguarded

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  [HeapG (IProp I B GF) Loc (Option Val)]
variable {β : Bound I} {d : Label I B GF U → IProp I B GF}

/-- The family above: the claim `m` is about the call `f #m` of the callback, at the empty mask,
with the postcondition `#m`. -/
abbrev calls (d : Label I B GF U → IProp I B GF) (f : Val) : Claims I B GF U Exp Val Int where
  dec _ := d
  mask _ := ∅
  expr m := hl(v(&f) #m)
  post _ m v := iprop(⌜v = hl_val(#m)⌝)

variable (β) in
/-- The import without the guard: `Claims.valid_of_fupdLe` with the first step against `J₁`,
the call specification of the weakest precondition after it, whose calls may run the licence of
`G`. -/
def Unguarded {C : Type _} (A : Claims I B GF U Exp Val C)
    (J : CallSpec (IProp I B GF) Exp Val) : Prop :=
  ∀ G c (J₁ : CallSpec (IProp I B GF) Exp Val), J₁ ≤ A.relative J G →
    wpStep β (A.dec G) J₁ (pwpConf β (A.dec G) J₁ ⊥)
      (A.mask c, A.expr c, A.post G c) ⊢ A.valid β J G c

/-- Without the guard every claim of the callback is known: the lower weakest precondition is one
call of the callback, from the claim itself, and the calls of the callback are runs of the
licence. -/
theorem known_of_unguarded {f : Val} (h : Unguarded β (calls d f) ∅) (m : Int) :
    ⊢ (calls d f).known β ∅ m := by
  refine Claims.known_cofix fun G _ hG => hG.trans ?_
  refine Entails.trans ?_ (h G m (callbackSpec G f) ?_)
  · refine Entails.trans ?_ pwp_unfold.1
    iintro HG
    iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
    iexists m
    iframe HG
    isplitr
    · ipureintro; exact ⟨rfl, empty_subset, rfl⟩
    · iintro %v %hv
      ipureintro; exact hv
  · exact CallSpec.le_union_left

theorem call_stuck : ¬Reducible (hl(v(&hl_val(#(0 : Int))) #(0 : Int)), (default : State)) := by
  rintro ⟨obs, e', σ', efs, hstep⟩
  have hsub : EctxLanguage.SubredexesAreValues hl(v(&hl_val(#(0 : Int))) #(0 : Int)) :=
    EctxItemLanguage.subredexes_are_values fun Ki e' heq => by
      cases Ki <;> cases heq <;> rfl
  cases EctxLanguage.baseStep_of_primStep hstep hsub

end Unguarded

/-- The import without the guard is unsound, under every bound and at every decoder of every world
with HeapLang's heap: it would prove a weakest precondition at the full mask of the stuck call
`#0 #0`, which adequacy refutes (`pwp_adequacy_heap`). -/
theorem not_unguarded {I : Type u} [Rank I] {M : Type} [UCMRA M] {GF : Type u → Type u}
    [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U] (β : Bound I)
    (d : Label I (HeapBase M) GF U → IProp I (HeapBase M) GF) :
    ¬Unguarded β (calls d hl_val(#(0 : Int))) ∅ := by
  intro h
  have hc := (known_of_unguarded h 0).trans <|
    Claims.known_plain.trans (gwp_mask_mono (NSet.subset_univ ∅))
  have := (pwp_adequacy_heap hc).not_stuck .refl _ (List.mem_singleton_self _)
  rcases this with hv | hr
  · exact Bool.false_ne_true hv
  · exact call_stuck hr

end Knowledge.UnguardedImport
end NoStepIndex

end
