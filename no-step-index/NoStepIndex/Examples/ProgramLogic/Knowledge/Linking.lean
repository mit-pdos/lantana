import NoStepIndex.Examples.ProgramLogic.Knowledge.Ambient

/-! # A lower library that runs the code of the library above it

The claims of `Examples/ProgramLogic/Knowledge/Ambient.lean` about `twice f` (`Ambient.claims`),
verified against an ambient call specification whose calls run the code `f` of a library above,
and taken into the family of claims of that library, whose known claims about `f` implement
those calls (`Claims.known_le_known`, `ProgramLogic/Knowledge/Claims.lean`):

1. **The lower library, for every token.** `callbackSpec P E f`: a call `f #n` at a mask that
   contains `E`, from the token `P n`, returns `#(n + 1)`. Against it, at every `P`, the claim
   `n` of `Ambient.claims d E f` is known from the tokens of its two calls (`lower_known`).
2. **The library above.** The family `upper d E f` has the claim `call n` about the call `f #n`
   of its own code, the claim `twice n` about `twice f #n` with the postcondition of the lower
   claim `n`, and the claim `above n` of step 3. Its ambient call specification is empty. At the
   token "the claim `call n` is known", each call of `callbackSpec` is a run of a known claim of
   `upper d E f` (`callback_le`), so the lower claim `n` is the known claim `twice n` above, over
   a larger domain (`upper_twice`, by `Claims.known_le_known`).
3. **Consequence.** A client that needs less than `twice n` says: the claim `above n` about the
   same call at the whole mask, which returns an integer above `n`, is known from `twice n`
   (`upper_above`, by `Claims.known_consequence`).
4. **The run.** For `f = incrV`, the claims `call n` are known (`incr_call_known`), so the claim
   `above 0` is, and it is a weakest precondition against the empty specification
   (`twice_closed`, `Claims.known_pwp`), to which adequacy applies: from the empty heap,
   `twice incrV #0` is safe and returns an integer above `0` (`twice_safe`,
   `pwp_adequacy_heap`). -/

noncomputable section

namespace NoStepIndex
namespace Knowledge.Linking
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Knowledge.Ambient (twice claims incrV)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {E : NSet Nm}

/-! ## The lower library -/

/-- **The specification of the callback `f`, from a token**: a call `f #n` at a mask that
contains `E`, from the token `P n`, returns `#(n + 1)`. -/
abbrev callbackSpec (P : Int → PROP) (E : NSet Nm) (f : Val) : CallSpec PROP Nm Exp Val where
  spec _ E' e Q := iprop(∃ n : Int, ⌜e = hl(v(&f) #n) ∧ NSet.Subset E E'⌝ ∗ P n ∗
    Q hl_val(#((n + 1 : Int))))
  mono _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ := by
    iintro ⟨⟨%n, %he, HP, HQ⟩, HQ'⟩
    iexists n
    isplitr
    · ipureintro; exact he
    isplitl [HP]
    · iexact HP
    · iapply HQ'
      iexact HQ
  not_value _ _ _ _ := by
    iintro ⟨%n, %he, -⟩
    ipureintro
    obtain ⟨rfl, -⟩ := he
    rfl
  mask_mono _ _ _ _ _ hE :=
    exists_mono fun _ => sep_mono_left (pure_mono fun h => ⟨h.1, h.2.trans hE⟩)

/-- **The lower library against the callback**: `twice f #n`, from the tokens of its two calls,
returns `#(n + 2)`. -/
theorem lower_spec (P : Int → PROP) (f : Val) (n : Int) :
    P n ∗ P (n + 1) ⊢ pwp S d (callbackSpec P E f) ⊥ E hl(v(&(twice f)) #n)
      (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) := by
  unfold twice
  iintro ⟨H₁, H₂⟩
  hl_pures
  hl_bind
  iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
  iexists n
  isplitr
  · ipureintro; exact ⟨rfl, NSet.Subset.refl _⟩
  isplitl [H₁]
  · iexact H₁
  iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
  iexists n + 1
  isplitr
  · ipureintro; exact ⟨rfl, NSet.Subset.refl _⟩
  isplitl [H₂]
  · iexact H₂
  ipureintro
  rw [Int.add_assoc]
  rfl

/-- **The lower claims are known, for every token**: the claim `n` of `Ambient.claims d E f`
against `callbackSpec P E f`, from the tokens of its two calls (`Claims.known_of_plain`). -/
theorem lower_known (P : Int → PROP) (f : Val) (n : Int) :
    P n ∗ P (n + 1) ⊢ (claims d E f).known S (callbackSpec P E f) n :=
  Claims.known_of_plain fun _ _ => lower_spec P f n

/-! ## The library above -/

/-- The claims of the library above. -/
inductive Claim where
  /-- The call `f #n` of its own code. -/
  | call (n : Int)
  /-- The call `twice f #n` of the lower library. -/
  | twice (n : Int)
  /-- The call `twice f #n`, at the whole mask, with a weaker postcondition. -/
  | above (n : Int)

/-- **The claims of the library above**: `call n` about `f #n` at the mask `E`, with the
postcondition `#(n + 1)`; `twice n` about `twice f #n` at the mask `E`, with the postcondition
`#(n + 2)`; `above n` about `twice f #n` at the whole mask, with the postcondition "an integer
above `n`". The decoder is `d` at every knowledge. -/
abbrev upper (d : K → PROP) (E : NSet Nm) (f : Val) : Claims PROP Nm K Exp Val Claim where
  dec _ := d
  mask
    | .call _ => E
    | .twice _ => E
    | .above _ => NSet.univ
  expr
    | .call n => hl(v(&f) #n)
    | .twice n => hl(v(&(twice f)) #n)
    | .above n => hl(v(&(twice f)) #n)
  post _
    | .call n, v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝)
    | .twice n, v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)
    | .above n, v => iprop(⌜∃ m : Int, v = hl_val(#m) ∧ n < m⌝)

/-- **Each call of the callback is a run of a known claim above**: at the token "the claim
`call n` is known", a call `f #n` of `callbackSpec` is a run, at any knowledge `G`, of the claim
`call n` from that token. -/
theorem callback_le (f : Val) (G : Claim → PROP) :
    callbackSpec (fun n => (upper d E f).known S ∅ (.call n)) E f ≤
      CallSpec.family ((upper d E f).known S ∅) ((upper d E f).runOne G) ∪ ∅ := by
  refine CallSpec.le_trans (fun _ _ _ _ => ?_) CallSpec.le_union_left
  dsimp only [CallSpec.family, Claims.runOne]
  iintro ⟨%n, %h, HP, HQ⟩
  obtain ⟨rfl, hE⟩ := h
  iexists Claim.call n
  isplitl [HP]
  · iexact HP
  isplitr
  · ipureintro; exact ⟨rfl, hE, rfl⟩
  · iintro %v %hv
    subst hv
    iexact HQ

/-- **The lower claim is a known claim above**, over a larger domain: the known claims `call n`
and `call (n + 1)` of the library above give its known claim `twice n` (`lower_known` at the
token "the claim `call n` is known", then `Claims.known_le_known`). -/
theorem upper_twice {S' : NSet Nm} (hS : NSet.Subset S S') (f : Val) (n : Int) :
    (upper d E f).known S' ∅ (.call n) ∗ (upper d E f).known S' ∅ (.call (n + 1)) ⊢
      (upper d E f).known S' ∅ (.twice n) :=
  (lower_known (S := S) (fun n => (upper d E f).known S' ∅ (.call n)) f n).trans <|
    Claims.known_le_known (c := n) rfl (NSet.Subset.refl _)
      (fun _ _ => SubWorld.of_subset hS) (fun G _ => callback_le f G) fun _ _ _ => .rfl

/-- **Consequence**: the known claim `twice n` gives the known claim `above n`, at the whole mask
with the weaker postcondition (`Claims.known_consequence`). -/
theorem upper_above (f : Val) (n : Int) :
    (upper d E f).known S ∅ (.twice n) ⊢ (upper d E f).known S ∅ (.above n) :=
  emp_sep.2.trans <| Claims.known_consequence (F := emp) rfl (fun _ _ => trivial)
    fun _ _ v => by
      iintro ⟨-, %hv⟩
      imodintro
      ipureintro
      exact ⟨n + 2, hv, Int.lt_add_of_pos_right n (by decide)⟩

/-! ## The run -/

/-- **The code above, for `f = incrV`**: `incrV #n` returns `#(n + 1)`, so the claim `call n` is
known (`Claims.known_of_plain`). -/
theorem incr_call_known (n : Int) : ⊢ (upper d E incrV).known S ∅ (.call n) :=
  Claims.known_of_plain fun _ _ => by
    show ⊢ pwp S d ∅ ⊥ E hl(v(&incrV) #n) (fun v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝))
    unfold incrV
    hl_pures
    hl_value
    ipureintro
    rfl

/-- **The lower code, run above and closed**: `twice incrV #0` returns an integer above `0`
against the empty specification, at the whole mask (`upper_twice`, `upper_above`,
`Claims.known_pwp`). -/
theorem twice_closed :
    ⊢ pwp S d ∅ ⊥ NSet.univ hl(v(&(twice incrV)) #0)
        (fun v => iprop(⌜∃ m : Int, v = hl_val(#m) ∧ 0 < m⌝)) :=
  (sep_emp.2.trans (sep_mono (incr_call_known _) (incr_call_known _))).trans <|
    (upper_twice (S := S) (E := NSet.univ) (NSet.Subset.refl S) incrV 0).trans <|
      (upper_above incrV 0).trans <|
        Claims.known_pwp (A := upper d NSet.univ incrV) (c := .above 0)

/-- **Adequacy**: from the empty heap no thread of `twice incrV #0` is ever stuck, and if the
main thread returns, it returns an integer above `0` (`pwp_adequacy_heap`, at the natural ranks
with no names). -/
theorem twice_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&(twice incrV)) #0)], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → ∃ m : Int, v = hl_val(#m) ∧ 0 < m) :=
  pwp_adequacy_heap (I := Nat) (G := Unit) (GF := Over NoNames RegF) (S := NSet.univ)
    (d := dec noNamesDec) twice_closed es' σ' hsteps

end Knowledge.Linking
end NoStepIndex

end
