module

public import NoStepIndex.ProgramLogic.Knowledge.Positions
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Examples.Model.Ranks.Naturals

/-! # Known claims against an ambient call specification, closed

A stored program that calls an operation which the knowledge does not implement, from its claims
to a closed program (`docs/two-foundations.md` §3). Against the ambient specification
`incrSpec f` (a call `f #n` returns `#(n + 1)`), the claims about `twice f`, which calls `f`
twice, are known by an ordinary weakest precondition (`twice_known`, `Claims.known_of_plain`), and
a client runs them (`client_spec`). `incr` implements the specification by a pure step
(`incr_step`), so the weakest precondition is one against the empty specification
(`client_closed`, `CallSpec.pwp_close`), and adequacy applies (`client_safe`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Knowledge.Ambient
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {E : NSet Nm}

/-! ## The operation and the stored program -/

/-- The specification of the operation `f`: a call `f #n` returns `#(n + 1)`. -/
abbrev incrSpec (f : Val) : CallSpec PROP Nm Exp Val :=
  CallSpec.triples (fun _ : Int => emp) (fun n => hl(v(&f) #n)) (fun _ => NSet.empty)
    fun n v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝)

/-- The stored program: `f` applied twice. -/
def twice (f : Val) : Val := hl_val(λ x, v(&f) (v(&f) x))

/-- The claims: the claim `n` is about `twice f #n`, at the mask `E`, with the postcondition
`#(n + 2)`. The decoder is `d` at every knowledge. -/
abbrev claims (d : K → PROP) (E : NSet Nm) (f : Val) : Claims PROP Nm K Exp Val Int where
  dec _ := d
  mask _ := E
  expr n := hl(v(&(twice f)) #n)
  post _ n v := iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)

/-- The stored program against an operation that asks for a token: if a call `f #n` asks for
`tok n` at a mask that contains `E'`, `twice f #n` returns `#(n + 2)` from the tokens of its two
calls. -/
theorem twice_spec_of (tok : Int → PROP) {E' : NSet Nm} (hE' : NSet.Subset E' E) (f : Val)
    (n : Int) :
    tok n ∗ tok (n + 1) ⊢ pwp S d (CallSpec.triples tok (fun n => hl(v(&f) #n)) (fun _ => E')
        fun n v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝)) ⊥ E hl(v(&(twice f)) #n)
      (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) := by
  unfold twice
  iintro ⟨H₁, H₂⟩
  hl_pures
  hl_bind
  iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
  iexists n
  isplitl [H₁]
  · iexact H₁
  isplitr
  · ipureintro; exact ⟨rfl, hE', rfl⟩
  iintro %v %hv
  subst hv
  iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
  iexists n + 1
  isplitl [H₂]
  · iexact H₂
  isplitr
  · ipureintro; exact ⟨rfl, hE', rfl⟩
  iintro %v %hv
  subst hv
  ipureintro
  rw [Int.add_assoc]
  rfl

theorem twice_spec (f : Val) (n : Int) :
    ⊢ pwp S d (incrSpec f) ⊥ E hl(v(&(twice f)) #n)
        (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) :=
  emp_sep.2.trans (twice_spec_of (fun _ => emp) (NSet.empty_subset _) f n)

theorem twice_known (f : Val) (n : Int) : ⊢ (claims d E f).known S (incrSpec f) n :=
  Claims.known_of_plain fun _ _ => twice_spec f n

/-! ## The client -/

/-- The client: `twice f` applied to its own result, from `#0`. -/
def client (f : Val) : Exp := hl(v(&(twice f)) (v(&(twice f)) #0))

theorem client_spec (f : Val) :
    ⊢ pwp S d (incrSpec f) ⊥ E (client f) (fun v => iprop(⌜v = hl_val(#4)⌝)) := by
  unfold client
  hl_bind
  iapply gwp_wand
  isplitl []
  · iapply Claims.known_plain (A := claims d E f) (S := S) (J := incrSpec f) (c := 0)
    iapply twice_known f 0
  · iintro %v %hv
    obtain rfl : v = hl_val(#(2 : Int)) := hv
    iapply gwp_wand
    isplitl []
    · iapply Claims.known_plain (A := claims d E f) (S := S) (J := incrSpec f) (c := 2)
      iapply twice_known f 2
    · iintro %v %hv
      ipureintro
      exact hv

/-! ## The closing -/

/-- The implementation of the operation: `λ x, x + #1`. -/
def incr : Val := hl_val(λ x, x + #1)

/-- The implementation meets the specification: each call `incr #n` takes a pure step into the
weakest precondition against `incrSpec incr ∪ ∅`, where it returns `#(n + 1)`. -/
theorem incr_step (E' : NSet Nm) (e : Exp) (Q : Val → PROP) :
    (incrSpec incr).spec (fun a => pwp S d (incrSpec incr ∪ ∅) ⊥ a.1 a.2.1 a.2.2) E' e Q ⊢
      wpStep S d ∅ (fun a => pwp S d (incrSpec incr ∪ ∅) ⊥ a.1 a.2.1 a.2.2) (E', e, Q) := by
  iintro ⟨%n, -, %he, HQ⟩
  obtain ⟨rfl, -, -⟩ := he
  iapply wpPre_wpStep
  iapply wpPre_pure_step (e₂ := hl(#n + #1))
    purePrimStep_beta
  hl_pures
  hl_value
  iapply HQ
  ipureintro; rfl

/-- The client of `incr`, closed: its weakest precondition against `incrSpec incr` is one against
the empty specification (`CallSpec.pwp_close`). -/
theorem client_closed :
    ⊢ pwp S d ∅ ⊥ E (client incr) (fun v => iprop(⌜v = hl_val(#4)⌝)) :=
  (client_spec incr).trans <| (gwp_mono_callSpec CallSpec.le_union_left).trans <|
    CallSpec.pwp_close incr_step

/-- From the empty heap no thread of the client of `incr` is stuck, and if the main thread
returns, it returns `#4` (`pwp_adequacy_nativeOnly`). -/
theorem client_safe (es' : List Exp) (σ' : State)
    (hsteps : ([client incr], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#4)) :=
  pwp_adequacy_nativeOnly (I := Nat) client_closed es' σ' hsteps

end Knowledge.Ambient
end NoStepIndex

end
