import NoStepIndex.Examples.ProgramLogic.Knowledge.Mutual

/-! # A lower library that runs a callback which re-enters it

The lower library `countV f #n` returns `#0` at `0` and otherwise calls the callback `f` at
`n - 1` and adds one. The library above passes its own code `stepV`, which calls `countV stepV`
again: the lower code runs the code above, which re-enters the lower code. Neither is known
before the other (`Claims.known_le_known` takes its tokens from claims known above), and on a
negative integer neither returns, so there is no induction on `n` either.

1. **The lower library, for every token.** `cbSpec T f`: a call `f #m`, from the token `T m`,
   returns `#m`. Against every interface that contains it, `countV f #n` takes a step of the
   program and then returns `#n` (`count_spec`).
2. **The library above.** The family `upper` has the claim `step n` about its own code
   `stepV #n` and the claim `count n` about the lower code at its callback, `countV stepV #n`. At
   a knowledge `G`, a call of the callback from `G (step m)` is a run of the licence
   (`cbSpec_le_iface`), so `count n` is valid at `G`, the step of the lower code being the guard
   (`Claims.valid_of_subWorld`, `count_valid`); `step n` is valid by its β-step and the run of
   `count n` (`step_valid`).
3. **The link.** Coinduction over the family knows both (`Claims.known_coind_map`,
   `upper_known`): `stepV #4` returns `#4` against the empty specification (`four_closed`), safe
   from the empty heap (`four_safe`). -/

noncomputable section

namespace NoStepIndex
namespace Knowledge.Reentrant
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Knowledge.Mutual (app2_step)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {E : NSet Nm}

/-! ## The lower library -/

/-- The lower code: `countV f #n` returns `#0` at `0`, and `f #(n - 1) + #1` otherwise. -/
def countV : Val := hl_val(λ f n, if n = #0 then #0 else f (n - #1) + #1)

/-- **The specification of the callback `f`, from a token**: a call `f #m`, from the token `T m`,
returns `#m`. -/
abbrev cbSpec (T : Int → PROP) (f : Val) : CallSpec PROP Nm Exp Val where
  spec _ _ e Q := iprop(∃ m : Int, ⌜e = hl(v(&f) #m)⌝ ∗ T m ∗ Q hl_val(#m))
  mono _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ := by
    iintro ⟨⟨%m, %he, HT, HQ⟩, HQ'⟩
    iexists m
    isplitr
    · ipureintro; exact he
    isplitl [HT]
    · iexact HT
    · iapply HQ'
      iexact HQ
  not_value _ _ _ _ := by
    iintro ⟨%m, %he, -⟩
    ipureintro; subst he; rfl
  mask_mono _ _ _ _ _ _ := .rfl

/-- **The lower library**: against every interface `J'` that contains the calls of the callback
`f` from the tokens `T m`, `countV f #n` takes a step of the program and then returns `#n`, from
the token of its call at `n - 1`. -/
theorem count_spec (T : Int → PROP) (f : Val) {J' : CallSpec PROP Nm Exp Val}
    (hJ : cbSpec T f ≤ J') (n : Int) (Q : Val → PROP) :
    T (n - 1) ∗ Q hl_val(#n) ⊢
      wpStep S d ∅ (fun a => pwp S d J' ⊥ a.1 a.2.1 a.2.2) (E, hl(v(&countV) v(&f) #n), Q) := by
  iintro ⟨HT, HQ⟩
  iapply wpPre_wpStep
  iapply wpPre_pure_step (app2_step (f := countV) (g := f) (n := n) rfl)
  dsimp only
  hl_norm
  hl_pures
  by_cases hn : n = 0
  · isimp only [show decide (n = 0) = true from decide_eq_true hn]
    hl_pures
    hl_value
    subst hn
    iexact HQ
  · isimp only [show decide (n = 0) = false from decide_eq_false hn]
    hl_pures
    hl_bind
    iapply CallSpec.gwp_call_le hJ
    iexists n - 1
    isplitr
    · ipureintro; rfl
    isplitl [HT]
    · iexact HT
    · hl_pures
      hl_value
      rw [Int.sub_add_cancel]
      iexact HQ

/-! ## The library above -/

/-- The code above: the lower code with itself as the callback. -/
def stepV : Val := hl_val(rec s n := v(&countV) s n)

/-- The claims of the library above. -/
inductive Claim where
  /-- Its own code, `stepV #n`. -/
  | step (n : Int)
  /-- The lower code at its callback, `countV stepV #n`. -/
  | count (n : Int)

/-- **The family above**: `step n` about `stepV #n` and `count n` about `countV stepV #n`, both
with the postcondition `#n`, at the empty mask. The decoder is `d` at every knowledge. -/
abbrev upper (d : K → PROP) : Claims PROP Nm K Exp Val Claim where
  dec _ := d
  mask _ := NSet.empty
  expr
    | .step n => hl(v(&stepV) #n)
    | .count n => hl(v(&countV) v(&stepV) #n)
  post _
    | .step n, v => iprop(⌜v = hl_val(#n)⌝)
    | .count n, v => iprop(⌜v = hl_val(#n)⌝)

omit [BIUpdate PROP] [Registry PROP Nm K] [HeapG PROP Loc (Option Val)] in
/-- **At a knowledge, a call of the callback is a run of the licence**: a call `stepV #m` from
`G (step m)` is a run of `step m`. -/
theorem cbSpec_le_iface {J : CallSpec PROP Nm Exp Val} (G : Claim → PROP) :
    cbSpec (fun m => G (.step m)) stepV ≤ (upper d).iface J G := by
  refine CallSpec.le_trans (fun _ E' _ _ => ?_) CallSpec.le_union_left
  rw [Claims.runSpec_spec]
  iintro ⟨%m, %h, HG, HQ⟩
  subst h
  iexists Claim.step m
  isplitl [HG]
  · iexact HG
  isplitr
  · ipureintro; exact ⟨rfl, NSet.empty_subset E', rfl⟩
  · iintro %v %hv
    subst hv
    iexact HQ

/-- **The lower code at the callback is valid** at every knowledge `G`, from the claim of the
callback at `n - 1` in `G`: `count_spec` at the tokens `G (step m)`, whose first step is the
guard (`Claims.valid_of_subWorld`). -/
theorem count_valid {J : CallSpec PROP Nm Exp Val} (G : Claim → PROP) (n : Int) :
    G (.step (n - 1)) ⊢ (upper d).valid S J G (.count n) :=
  (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans <|
    (count_spec (S := S) (d := d) (E := NSet.empty) (fun m => G (.step m)) stepV
      (cbSpec_le_iface (J := J) G) n ((upper d).post G (.count n))).trans <|
    (upper d).valid_of_subWorld (c := .count n) (SubWorld.refl S d) (CallSpec.empty_le _)
      (CallSpec.le_refl _) (NSet.Subset.refl _) fun _ => .rfl

/-- **The code above is valid** at every knowledge `G`, from the claim of the lower code in `G`:
after its β-step it runs that claim (`Claims.gwp_run_post`). -/
theorem step_valid {J : CallSpec PROP Nm Exp Val} (G : Claim → PROP) (n : Int) :
    G (.count n) ⊢ (upper d).valid S J G (.step n) :=
  ((upper d).gwp_run_post (S := S) (c := .count n) CallSpec.le_union_left
    (NSet.Subset.refl _) rfl).trans
    (Claims.valid_of_pure_step (A := upper d) (c := .step n)
      (e' := hl(v(&countV) v(&stepV) #n))
      (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial))

/-! ## The link -/

/-- **The two libraries, linked**: every claim of `upper` is known, by coinduction over the
family (`Claims.known_coind_map`). -/
theorem upper_known {J : CallSpec PROP Nm Exp Val} (c : Claim) : ⊢ (upper d).known S J c :=
  Claims.known_coind_map (X := fun _ => emp) id (fun G _ hX c => match c with
    | .step n => (hX (.count n)).trans (step_valid G n)
    | .count n => (hX (.step (n - 1))).trans (count_valid G n)) c

/-- **`stepV #4`, closed**: the known claim runs against the empty specification
(`Claims.known_pwp`). -/
theorem four_closed : ⊢ pwp S d ∅ ⊥ E hl(v(&stepV) #(4 : Int))
    (fun v => iprop(⌜v = hl_val(#(4 : Int))⌝)) :=
  (upper_known (S := S) (d := d) (J := ∅) (.step 4)).trans <|
    Claims.known_pwp.trans (gwp_mask_mono (NSet.empty_subset E))

/-- **Adequacy**: from the empty heap no thread of `stepV #4` is ever stuck, and if the main
thread returns, it returns `#4` (`pwp_adequacy_heap`). -/
theorem four_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&stepV) #(4 : Int))], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → v = hl_val(#(4 : Int))) :=
  pwp_adequacy_heap (I := Nat) (G := Unit) (GF := Over NoNames RegF) (S := NSet.univ)
    (d := dec noNamesDec) four_closed es' σ' hsteps

end Knowledge.Reentrant
end NoStepIndex

end
