module

public import NoStepIndex.ProgramLogic.Knowledge.Positions
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy

/-! # A lower library that runs a callback which re-enters it

The lower library `count f #n` calls its callback `f` at `n - 1` and adds one; the library above
passes its own program `step`, which calls `count step` again (`docs/two-foundations.md` §3).
Neither is known before the other, and on a negative integer neither returns, so there is no
induction on `n` either. The lower library is proved against every call specification that
contains the callback (`count_spec`); in the family above a call of the callback is a run of the
licence, the step of the lower program being the guard (`count_valid`), and coinduction over the
family knows both (`upper_known`, `four_safe`). Each statement holds under every bound and at every
decoder; adequacy takes the closed program under the top. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Knowledge.Reentrant
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation Ordinals

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  [HeapG (IProp I B GF) Loc (Option Val)]
variable {β : Bound I} {d : Label I B GF U → IProp I B GF} {E : NSet Name}

/-! ## The lower library -/

/-- The lower program: `count f #n` returns `#0` at `0`, and `f #(n - 1) + #1` otherwise. -/
def count : Val := hl_val(λ f n, if n = #0 then #0 else f (n - #1) + #1)

/-- The specification of the callback `f`, from a token: a call `f #m`, from the token `tok m`,
returns `#m`. -/
abbrev callbackSpec (tok : Int → IProp I B GF) (f : Val) : CallSpec (IProp I B GF) Exp Val :=
  CallSpec.triples tok (fun m => hl(v(&f) #m)) (fun _ => ∅)
    fun m v => iprop(⌜v = hl_val(#m)⌝)

/-- The lower library: against every call specification that contains the calls of the callback,
`count f #n` takes a step of the program and then returns `#n`, from the token of its call at
`n - 1`. -/
theorem count_spec (tok : Int → IProp I B GF) (f : Val) {J : CallSpec (IProp I B GF) Exp Val}
    (hJ : callbackSpec tok f ≤ J) (n : Int) (Φ : Val → IProp I B GF) :
    tok (n - 1) ∗ Φ hl_val(#n) ⊢
      wpStep β d ∅ (pwpConf β d J ⊥) (E, hl(v(&count) v(&f) #n), Φ) := by
  iintro ⟨Htok, HΦ⟩
  iapply wpPre_wpStep
  iapply wpPre_pure_step (pure_step_app2 (fv := count) (v₁ := f) (v₂ := hl_val(#n)) rfl)
  dsimp only [pwpConf, gwpConf]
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
    iframe Htok
    isplitr
    · ipureintro; exact ⟨rfl, empty_subset, rfl⟩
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
abbrev upper (d : Label I B GF U → IProp I B GF) : Claims I B GF U Exp Val Claim where
  dec _ := d
  mask _ := ∅
  expr
    | .step n => hl(v(&step) #n)
    | .count n => hl(v(&count) v(&step) #n)
  post _
    | .step n, v => iprop(⌜v = hl_val(#n)⌝)
    | .count n, v => iprop(⌜v = hl_val(#n)⌝)

omit [InvIn GF U] [HeapG (IProp I B GF) Loc (Option Val)] in
theorem callbackSpec_le_relative {J : CallSpec (IProp I B GF) Exp Val} (G : Claim → IProp I B GF) :
    callbackSpec (fun m => G (.step m)) step ≤ (upper d).relative J G := by
  refine CallSpec.le_trans (fun _ E' _ _ => ?_) CallSpec.le_union_left
  rw [Claims.licence_spec]
  iintro ⟨%m, H⟩
  iexists Claim.step m
  iexact H

/-- The lower program at the callback is valid at every knowledge, from the claim of the callback
at `n - 1`: the first step of `count_spec` is the guard (`Claims.valid_of_fupdLe`). -/
theorem count_valid {J : CallSpec (IProp I B GF) Exp Val} (G : Claim → IProp I B GF) (n : Int) :
    G (.step (n - 1)) ⊢ (upper d).valid β J G (.count n) :=
  (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans <|
    (count_spec (β := β) (E := ∅) (fun m => G (.step m)) step
      (callbackSpec_le_relative (J := J) G) n ((upper d).post G (.count n))).trans <|
    (upper d).valid_of_fupdLe (c := .count n) (FUpdLe.refl β d) (CallSpec.empty_le _)
      (CallSpec.le_refl _) subset_refl fun _ => .rfl

theorem step_valid {J : CallSpec (IProp I B GF) Exp Val} (G : Claim → IProp I B GF) (n : Int) :
    G (.count n) ⊢ (upper d).valid β J G (.step n) :=
  ((upper d).gwp_run_post (β := β) (c := .count n) CallSpec.le_union_left
    subset_refl rfl).trans
    (Claims.valid_of_pure_step (A := upper d) (c := .step n)
      (e' := hl(v(&count) v(&step) #n))
      purePrimStep_beta)

/-! ## The link -/

/-- The two libraries, linked: every claim of `upper` is known, by coinduction over the family
(`Claims.known_cofix_map`). -/
theorem upper_known {J : CallSpec (IProp I B GF) Exp Val} (c : Claim) : ⊢ (upper d).known β J c :=
  Claims.known_cofix_map (P := fun _ => emp) id (fun G _ hP c => match c with
    | .step n => (hP (.count n)).trans (step_valid G n)
    | .count n => (hP (.step (n - 1))).trans (count_valid G n)) c

theorem four_closed : ⊢ pwp β d ∅ ⊥ E hl(v(&step) #(4 : Int))
    (fun v => iprop(⌜v = hl_val(#(4 : Int))⌝)) :=
  (upper_known (β := β) (J := ∅) (.step 4)).trans <|
    Claims.known_plain.trans (gwp_mask_mono empty_subset)

/-- From the empty heap no thread of `step #4` is stuck, and if the main thread returns, it
returns `#4` (`pwp_adequacy_nativeOnly`). -/
theorem four_safe : Adequate hl(v(&step) #(4 : Int)) default (fun v => v = hl_val(#(4 : Int))) :=
  pwp_adequacy_nativeOnly (I := Ordinal.{0}) (β := ⊤) four_closed

end Knowledge.Reentrant
end NoStepIndex

end
