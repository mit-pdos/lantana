import NoStepIndex.Examples.ProgramLogic.Knowledge.Mutual

/-! # A lower library that runs a callback which re-enters it

The lower library `count f #n` calls its callback `f` at `n - 1` and adds one; the library above
passes its own program `step`, which calls `count step` again (`docs/two-foundations.md` §3).
Neither is known before the other, and on a negative integer neither returns, so there is no
induction on `n` either. The lower library is proved against every call specification that
contains the callback (`count_spec`); in the family above a call of the callback is a run of the
licence, the step of the lower program being the guard (`count_valid`), and coinduction over the
family knows both (`upper_known`, `four_safe`). -/

noncomputable section

namespace NoStepIndex
namespace Knowledge.Reentrant
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {E : NSet Nm}

/-! ## The lower library -/

/-- The lower program: `count f #n` returns `#0` at `0`, and `f #(n - 1) + #1` otherwise. -/
def count : Val := hl_val(λ f n, if n = #0 then #0 else f (n - #1) + #1)

/-- The specification of the callback `f`, from a token: a call `f #m`, from the token `tok m`,
returns `#m`. -/
abbrev callbackSpec (tok : Int → PROP) (f : Val) : CallSpec PROP Nm Exp Val :=
  CallSpec.triples tok (fun m => hl(v(&f) #m)) (fun _ => NSet.empty)
    fun m v => iprop(⌜v = hl_val(#m)⌝)

/-- The lower library: against every call specification that contains the calls of the callback,
`count f #n` takes a step of the program and then returns `#n`, from the token of its call at
`n - 1`. -/
theorem count_spec (tok : Int → PROP) (f : Val) {J : CallSpec PROP Nm Exp Val}
    (hJ : callbackSpec tok f ≤ J) (n : Int) (Φ : Val → PROP) :
    tok (n - 1) ∗ Φ hl_val(#n) ⊢
      wpStep S d ∅ (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, hl(v(&count) v(&f) #n), Φ) := by
  iintro ⟨Htok, HΦ⟩
  iapply wpPre_wpStep
  iapply wpPre_pure_step (pure_step_app2 (fv := count) (v₁ := f) (v₂ := hl_val(#n)) rfl)
  dsimp only
  hl_norm
  hl_pures
  by_cases hn : n = 0
  · isimp only [show decide (n = 0) = true from decide_eq_true hn]
    hl_pures
    hl_value
    subst hn
    iexact HΦ
  · isimp only [show decide (n = 0) = false from decide_eq_false hn]
    hl_pures
    hl_bind
    iapply CallSpec.gwp_call_le hJ
    iexists n - 1
    isplitl [Htok]
    · iexact Htok
    isplitr
    · ipureintro; exact ⟨rfl, NSet.empty_subset _, rfl⟩
    · iintro %v %hv
      subst hv
      hl_pures
      hl_value
      rw [Int.sub_add_cancel]
      iexact HΦ

/-! ## The library above -/

/-- The program above: the lower program with itself as the callback. -/
def step : Val := hl_val(rec s n := v(&count) s n)

/-- The claims of the library above. -/
inductive Claim where
  /-- Its own program, `step #n`. -/
  | step (n : Int)
  /-- The lower program at its callback, `count step #n`. -/
  | count (n : Int)

/-- The family above: `step n` about `step #n` and `count n` about `count step #n`, both with
the postcondition `#n`, at the empty mask. The decoder is `d` at every knowledge. -/
abbrev upper (d : K → PROP) : Claims PROP Nm K Exp Val Claim where
  dec _ := d
  mask _ := NSet.empty
  expr
    | .step n => hl(v(&step) #n)
    | .count n => hl(v(&count) v(&step) #n)
  post _
    | .step n, v => iprop(⌜v = hl_val(#n)⌝)
    | .count n, v => iprop(⌜v = hl_val(#n)⌝)

omit [BIUpdate PROP] [Registry PROP Nm K] [HeapG PROP Loc (Option Val)] in
theorem callbackSpec_le_relative {J : CallSpec PROP Nm Exp Val} (G : Claim → PROP) :
    callbackSpec (fun m => G (.step m)) step ≤ (upper d).relative J G := by
  refine CallSpec.le_trans (fun _ E' _ _ => ?_) CallSpec.le_union_left
  rw [Claims.licence_spec]
  iintro ⟨%m, H⟩
  iexists Claim.step m
  iexact H

/-- The lower program at the callback is valid at every knowledge, from the claim of the callback
at `n - 1`: the first step of `count_spec` is the guard (`Claims.valid_of_fupdLe`). -/
theorem count_valid {J : CallSpec PROP Nm Exp Val} (G : Claim → PROP) (n : Int) :
    G (.step (n - 1)) ⊢ (upper d).valid S J G (.count n) :=
  (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans <|
    (count_spec (S := S) (E := NSet.empty) (fun m => G (.step m)) step
      (callbackSpec_le_relative (J := J) G) n ((upper d).post G (.count n))).trans <|
    (upper d).valid_of_fupdLe (c := .count n) (FUpdLe.refl S d) (CallSpec.empty_le _)
      (CallSpec.le_refl _) (NSet.Subset.refl _) fun _ => .rfl

theorem step_valid {J : CallSpec PROP Nm Exp Val} (G : Claim → PROP) (n : Int) :
    G (.count n) ⊢ (upper d).valid S J G (.step n) :=
  ((upper d).gwp_run_post (S := S) (c := .count n) CallSpec.le_union_left
    (NSet.Subset.refl _) rfl).trans
    (Claims.valid_of_pure_step (A := upper d) (c := .step n)
      (e' := hl(v(&count) v(&step) #n))
      (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial))

/-! ## The link -/

/-- The two libraries, linked: every claim of `upper` is known, by coinduction over the family
(`Claims.known_cofix_map`). -/
theorem upper_known {J : CallSpec PROP Nm Exp Val} (c : Claim) : ⊢ (upper d).known S J c :=
  Claims.known_cofix_map (P := fun _ => emp) id (fun G _ hP c => match c with
    | .step n => (hP (.count n)).trans (step_valid G n)
    | .count n => (hP (.step (n - 1))).trans (count_valid G n)) c

theorem four_closed : ⊢ pwp S d ∅ ⊥ E hl(v(&step) #(4 : Int))
    (fun v => iprop(⌜v = hl_val(#(4 : Int))⌝)) :=
  (upper_known (S := S) (J := ∅) (.step 4)).trans <|
    Claims.known_plain.trans (gwp_mask_mono (NSet.empty_subset E))

/-- From the empty heap no thread of `step #4` is stuck, and if the main thread returns, it
returns `#4` (`pwp_adequacy_nativeOnly`). -/
theorem four_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&step) #(4 : Int))], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → v = hl_val(#(4 : Int))) :=
  pwp_adequacy_nativeOnly (I := Nat) four_closed es' σ' hsteps

end Knowledge.Reentrant
end NoStepIndex

end
