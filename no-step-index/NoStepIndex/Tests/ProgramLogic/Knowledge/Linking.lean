module

public import NoStepIndex.Tests.ProgramLogic.Knowledge.Ambient

/-! # A lower library that runs the program of the library above it

A link between two families of claims (`Claims.known_le_known`): the claims of `Ambient.lean`
about `twice f`, against calls that run the program `f` of a library above, are known claims of
that library (`upper_twice`); a client that needs less takes a consequence (`upper_above`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Knowledge.Linking
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation Ordinals
open Knowledge.Ambient (twice claims)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF} {E : NSet Name}

/-! ## The lower library -/

/-- The specification of the callback `f`: `f #n`, from the token `tok n`, returns `#(n + 1)`. -/
abbrev callbackSpec (tok : Int → iProp B GF) (E : NSet Name) (f : Val) :
    CallSpec B GF Exp Val :=
  CallSpec.triples tok (fun n => hl(&f #n)) (fun _ => E)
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

/-- The claims of the library above, with no precondition and the decoder `d` at every knowledge. -/
abbrev upper (d : Label Ordinal.{0} B GF U → iProp B GF) (E : NSet Name) (f : Val) :
    Claims B GF U Exp Val Claim where
  dec _ := d
  mask
    | .call _ => E
    | .twice _ => E
    | .above _ => ⊤
  expr
    | .call n => hl(&f #n)
    | .twice n => hl(&(twice f) #n)
    | .above n => hl(&(twice f) #n)
  pre _ _ := iprop(True)
  post _
    | .call n, v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝)
    | .twice n, v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)
    | .above n, v => iprop(⌜∃ m : Int, v = hl_val(#m) ∧ n < m⌝)

theorem callback_le (f : Val) (G : Claim → iProp B GF) :
    callbackSpec (fun n => (upper d E f).known β ∅ (.call n)) E f ≤
      CallSpec.family ((upper d E f).known β ∅) ((upper d E f).runOne G) ∪ ∅ := by
  refine CallSpec.le_trans (fun _ _ _ _ => ?_) CallSpec.le_union_left
  rw [Claims.family_runOne_spec]
  iintro ⟨%n, Htok, Hh, HQ⟩
  iexists Claim.call n
  iframe Htok Hh HQ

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

end Tests.ProgramLogic.Knowledge.Linking
end NoStepIndex

end
