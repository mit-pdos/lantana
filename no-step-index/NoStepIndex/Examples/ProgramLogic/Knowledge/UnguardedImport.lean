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
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Knowledge.Reentrant (callbackSpec)

universe u

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP}

/-- The family above: the claim `m` is about the call `f #m` of the callback, at the empty mask,
with the postcondition `#m`. -/
abbrev calls (d : K → PROP) (f : Val) : Claims PROP Nm K Exp Val Int where
  dec _ := d
  mask _ := NSet.empty
  expr m := hl(v(&f) #m)
  post _ m v := iprop(⌜v = hl_val(#m)⌝)

variable (S) in
/-- The import without the guard: `Claims.valid_of_fupdLe` with the first step against `J₁`,
the call specification of the weakest precondition after it, whose calls may run the licence of
`G`. -/
def Unguarded {C : Type _} (A : Claims PROP Nm K Exp Val C) (J : CallSpec PROP Nm Exp Val) :
    Prop :=
  ∀ G c (J₁ : CallSpec PROP Nm Exp Val), J₁ ≤ A.relative J G →
    wpStep S (A.dec G) J₁ (fun a => pwp S (A.dec G) J₁ ⊥ a.1 a.2.1 a.2.2)
      (A.mask c, A.expr c, A.post G c) ⊢ A.valid S J G c

/-- Without the guard every claim of the callback is known: the lower weakest precondition is one
call of the callback, from the claim itself, and the calls of the callback are runs of the
licence. -/
theorem known_of_unguarded {f : Val} (h : Unguarded S (calls d f) ∅) (m : Int) :
    ⊢ (calls d f).known S ∅ m := by
  refine Claims.known_cofix fun G _ hG => hG.trans ?_
  refine Entails.trans ?_ (h G m (callbackSpec G f) ?_)
  · refine Entails.trans ?_ pwp_unfold.1
    iintro HG
    iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
    iexists m
    isplitl [HG]
    · iexact HG
    isplitr
    · ipureintro; exact ⟨rfl, NSet.empty_subset _, rfl⟩
    · iintro %v %hv
      ipureintro; exact hv
  · exact CallSpec.le_union_left

theorem call_stuck : ¬Reducible (hl(v(&hl_val(#(0 : Int))) #(0 : Int)), (default : State)) := by
  rintro ⟨obs, e', σ', efs, hstep⟩
  have hsub : EctxLanguage.SubredexesAreValues hl(v(&hl_val(#(0 : Int))) #(0 : Int)) :=
    EctxItemLanguage.subredexes_are_values fun Ki e' heq => by
      cases Ki <;> cases heq <;> rfl
  cases EctxLanguage.baseStep_of_primStep hstep hsub

/-- The import without the guard is unsound, at every decoder of every world with HeapLang's
heap: it would prove a closed weakest precondition of the stuck call `#0 #0`, which adequacy
refutes (`pwp_adequacy_heap`). -/
theorem not_unguarded {I : Type u} [Rank I] {M : Type} [UCMRA M] {GF : Type u → Type u}
    [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]
    (d : Label I (HeapBase M) GF U → IProp I (HeapBase M) GF) :
    ¬Unguarded NSet.univ (calls d hl_val(#(0 : Int))) ∅ := by
  intro h
  have hc := (known_of_unguarded h 0).trans <|
    Claims.known_plain.trans (gwp_mask_mono (NSet.empty_subset NSet.univ))
  have := (pwp_adequacy_heap hc [_] default .refl).1 _
    (List.mem_singleton_self _)
  rcases this with hv | hr
  · exact Bool.false_ne_true hv
  · exact call_stuck hr

end Knowledge.UnguardedImport
end NoStepIndex

end
