module

public import NoStepIndex.Examples.ProgramLogic.Knowledge.Ambient

/-! # A lower library that runs the program of the library above it

A test of the link between two families of claims of the tower (`Claims.known_le_known`,
`Claims.known_consequence`). The claims of `Examples/ProgramLogic/Knowledge/Ambient.lean` about
`twice f`, verified against an ambient specification whose calls run the program `f` of a library
above, from a token (`lower_known`), and taken into the family of claims of that library, whose
known claims about `f` implement those calls (`upper_twice`, `Claims.known_le_known`;
`docs/two-foundations.md` §3). Both families are known under the same bound and at the same decoder,
so the link compares no masked updates (`FUpdLe.refl`). A client that needs less takes a consequence
(`upper_above`, `Claims.known_consequence`). For `f = incr` the result is closed against the empty
specification (`twice_closed`), and adequacy applies under the top (`twice_safe`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Knowledge.Linking
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation Ordinals
open Knowledge.Ambient (twice claims incr)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapIn Loc (Option Val) B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF} {E : NSet Name}

/-! ## The lower library -/

/-- The specification of the callback `f`, from a token: a call `f #n` at a mask that contains
`E`, from the token `tok n`, returns `#(n + 1)`. -/
abbrev callbackSpec (tok : Int → iProp B GF) (E : NSet Name) (f : Val) :
    CallSpec B GF Exp Val :=
  CallSpec.triples tok (fun n => hl(v(&f) #n)) (fun _ => E)
    fun n v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝)

theorem lower_known (tok : Int → iProp B GF) (f : Val) (n : Int) :
    tok n ∗ tok (n + 1) ⊢ (claims d E f).known β (callbackSpec tok E f) n :=
  Claims.known_of_plain fun _ _ =>
    wand_intro (sep_elim_left.trans (Knowledge.Ambient.twice_spec_of tok subset_refl f n))

/-! ## The library above -/

/-- The claims of the library above. -/
inductive Claim where
  /-- The call `f #n` of its own program. -/
  | call (n : Int)
  /-- The call `twice f #n` of the lower library. -/
  | twice (n : Int)
  /-- The call `twice f #n`, at the full mask, with a weaker postcondition. -/
  | above (n : Int)

/-- The claims of the library above, with no precondition: `call n` about `f #n`, with the
postcondition `#(n + 1)`; `twice n` about `twice f #n`, with the postcondition `#(n + 2)`;
`above n` about `twice f #n` at the full mask, with the postcondition "an integer above `n`". The
decoder is `d` at every knowledge. -/
abbrev upper (d : Label Ordinal.{0} B GF U → iProp B GF) (E : NSet Name) (f : Val) :
    Claims B GF U Exp Val Claim where
  dec _ := d
  mask
    | .call _ => E
    | .twice _ => E
    | .above _ => NSet.univ
  expr
    | .call n => hl(v(&f) #n)
    | .twice n => hl(v(&(twice f)) #n)
    | .above n => hl(v(&(twice f)) #n)
  pre _ _ := iprop(True)
  post _
    | .call n, v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝)
    | .twice n, v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)
    | .above n, v => iprop(⌜∃ m : Int, v = hl_val(#m) ∧ n < m⌝)

/-- Each call of the callback is a run of a known claim above: at the token "the claim `call n`
is known", a call `f #n` of `callbackSpec` is a run of the claim `call n`. -/
theorem callback_le (f : Val) (G : Claim → iProp B GF) :
    callbackSpec (fun n => (upper d E f).known β ∅ (.call n)) E f ≤
      CallSpec.family ((upper d E f).known β ∅) ((upper d E f).runOne G) ∪ ∅ := by
  refine CallSpec.le_trans (fun _ _ _ _ => ?_) CallSpec.le_union_left
  rw [Claims.family_runOne_spec]
  iintro ⟨%n, Htok, Hh, HQ⟩
  iexists Claim.call n
  iframe Htok Hh HQ

/-- The lower claim is a known claim above (`lower_known` at the token "the claim `call n` is
known", then `Claims.known_le_known`). -/
theorem upper_twice (f : Val) (n : Int) :
    (upper d E f).known β ∅ (.call n) ∗ (upper d E f).known β ∅ (.call (n + 1)) ⊢
      (upper d E f).known β ∅ (.twice n) :=
  (lower_known (fun n => (upper d E f).known β ∅ (.call n)) f n).trans <|
    Claims.known_le_known (c := n) rfl subset_refl
      (fun _ _ => FUpdLe.refl β d) (fun G _ => callback_le f G) (fun _ _ => .rfl)
      fun _ _ _ => .rfl

theorem upper_above (f : Val) (n : Int) :
    (upper d E f).known β ∅ (.twice n) ⊢ (upper d E f).known β ∅ (.above n) :=
  emp_sep.2.trans <| Claims.known_consequence (R := emp) rfl (NSet.subset_univ _)
    fun _ _ => by
      iintro ⟨-, -⟩
      imodintro
      isplitr
      · itrivial
      iintro %v %hv
      imodintro
      ipureintro
      exact ⟨n + 2, hv, Int.lt_add_of_pos_right n (by decide)⟩

/-! ## The run -/

theorem incr_call_known (n : Int) : ⊢ (upper d E incr).known β ∅ (.call n) :=
  Claims.known_of_plain fun _ _ => wand_intro (sep_elim_left.trans (Knowledge.Ambient.incr_wp n))

theorem twice_closed :
    ⊢ pwp β d ∅ ⊥ NSet.univ hl(v(&(twice incr)) #0)
        (fun v => iprop(⌜∃ m : Int, v = hl_val(#m) ∧ 0 < m⌝)) :=
  (sep_emp.2.trans (sep_mono (incr_call_known _) (incr_call_known _))).trans <|
    (upper_twice (β := β) (E := NSet.univ) incr 0).trans <|
      (upper_above incr 0).trans <|
        (Claims.known_plain (A := upper d NSet.univ incr) (c := .above 0)).trans
          (sep_true_mpr.trans wand_elim_left)

/-- From every state no thread of `twice incr #0` is stuck, and if the main thread returns, it
returns an integer above `0` (`pwp_adequacy_heap`, at the world with native labels only). -/
theorem twice_safe (σ : State) :
    Adequate hl(v(&(twice incr)) #0) σ (fun v => ∃ m : Int, v = hl_val(#m) ∧ 0 < m) :=
  pwp_adequacy_heap (M := Unit) (GF := Over NativeOnly RegF) (d := dec nativeOnlyInterp) (β := ⊤)
    twice_closed

end Tests.ProgramLogic.Knowledge.Linking
end NoStepIndex

end
