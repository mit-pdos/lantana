import NoStepIndex.Examples.ProgramLogic.Knowledge.Reentrant

/-! # Without the guard, a library and its callback prove anything

`Claims.valid_of_subWorld` imports a judgment whose first step is a step against the ambient
specification, after which its calls may run the licence. Without that guard the import is
unsound. The witness is a lower library that is the call `f #m` of its callback itself,
verified against `Reentrant.cbSpec G f` by that call, and a family above whose claim `m` is about
the same call, so that each call of the callback is a run of the licence. The unguarded import
(`UnguardedImport`) makes each claim valid at every knowledge that holds it, so known
(`Claims.known_fix`) for every `f` (`known_of_unguarded`). At `f = #0` the call `#0 #0` is stuck
(`call_stuck`), which adequacy refutes (`not_unguarded`). -/

noncomputable section

namespace NoStepIndex
namespace Knowledge.UnguardedImport
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Knowledge.Reentrant (cbSpec)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP}

/-- **The family above**: the claim `m` is about the call `f #m` of the callback, at the empty
mask, with the postcondition `#m`. -/
abbrev calls (d : K → PROP) (f : Val) : Claims PROP Nm K Exp Val Int where
  dec _ := d
  mask _ := NSet.empty
  expr m := hl(v(&f) #m)
  post _ m v := iprop(⌜v = hl_val(#m)⌝)

variable (S) in
/-- **The import without the guard**: `Claims.valid_of_subWorld` at the world of `G` with the
first step against `J₁`, the interface of the judgment after it, whose calls may run the licence
of `G`. -/
def Unguarded {C : Type _} (A : Claims PROP Nm K Exp Val C) (J : CallSpec PROP Nm Exp Val) :
    Prop :=
  ∀ G c (J₁ : CallSpec PROP Nm Exp Val), J₁ ≤ A.iface J G →
    wpStep S (A.dec G) J₁ (fun a => pwp S (A.dec G) J₁ ⊥ a.1 a.2.1 a.2.2)
      (A.mask c, A.expr c, A.post G c) ⊢ A.valid S J G c

/-- **Without the guard every claim of the callback is known**: the lower judgment is one call of
the callback, from the claim itself (`CallSpec.gwp_call_le`), and the calls of the callback from
`G` are runs of the licence of `G`. -/
theorem known_of_unguarded {f : Val} (h : Unguarded S (calls d f) ∅) (m : Int) :
    ⊢ (calls d f).known S ∅ m := by
  refine Claims.known_fix fun G _ hG => hG.trans ?_
  refine Entails.trans ?_ (h G m (cbSpec G f) ?_)
  · refine Entails.trans ?_ pwp_unfold.1
    iintro HG
    iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
    iexists m
    isplitr
    · ipureintro; rfl
    isplitl [HG]
    · iexact HG
    · ipureintro; rfl
  · refine CallSpec.le_trans (fun _ E' _ _ => ?_) CallSpec.le_union_left
    rw [Claims.runSpec_spec]
    iintro ⟨%k, %hk, HG, HQ⟩
    subst hk
    iexists k
    isplitl [HG]
    · iexact HG
    isplitr
    · ipureintro; exact ⟨rfl, NSet.empty_subset E', rfl⟩
    · iintro %v %hv
      subst hv
      iexact HQ

/-- **The call of `#0` is stuck.** -/
theorem call_stuck : ¬Reducible (hl(v(&hl_val(#(0 : Int))) #(0 : Int)), (default : State)) := by
  rintro ⟨obs, e', σ', efs, hstep⟩
  have hsub : EctxLanguage.SubredexesAreValues hl(v(&hl_val(#(0 : Int))) #(0 : Int)) :=
    EctxItemLanguage.subredexes_are_values fun Ki e' heq => by
      cases Ki <;> cases heq <;> rfl
  cases EctxLanguage.baseStep_of_primStep hstep hsub

/-- **The import without the guard is unsound**: at the natural ranks with no names, it would
make the stuck call `#0 #0` a closed judgment (`known_of_unguarded`, `Claims.known_pwp`), which
adequacy refutes (`pwp_adequacy_heap`). -/
theorem not_unguarded :
    ¬Unguarded NSet.univ (calls (dec (I := Nat) (B := HeapCam Loc (Option Val) × Unit)
      (GF := Over NoNames RegF) noNamesDec) hl_val(#(0 : Int))) ∅ := by
  intro h
  have hc := (known_of_unguarded h 0).trans <|
    Claims.known_pwp.trans (gwp_mask_mono (NSet.empty_subset NSet.univ))
  have := (pwp_adequacy_heap hc [_] default .refl).1 _
    (List.mem_singleton_self _)
  rcases this with hv | hr
  · exact absurd hv (by decide)
  · exact call_stuck hr

end Knowledge.UnguardedImport
end NoStepIndex

end
