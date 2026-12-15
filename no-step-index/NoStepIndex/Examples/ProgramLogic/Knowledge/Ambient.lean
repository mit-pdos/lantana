import NoStepIndex.ProgramLogic.Knowledge.Positions
import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.HeapLang.Adequacy

/-! # Known claims against an ambient call specification, closed

Stored code that calls an operation which the knowledge does not implement, from its claims to a
closed program (`ProgramLogic/Knowledge/Claims.lean`, `ProgramLogic/Judgment/Call.lean`):

1. **The operation.** `incrSpec f`: a call `f #n` returns `#(n + 1)`. It is the ambient call
   specification of the claims.
2. **The claims.** The claim `n` of `claims d E f` is about `twice f #n`, which calls `f` twice,
   with the postcondition `#(n + 2)`. Its plain weakest precondition is an ordinary weakest
   precondition against `incrSpec f` (`twice_spec`: the β-step, then two calls,
   `CallSpec.gwp_call_le`), so the claim is known (`twice_known`, `Claims.known_of_plain`).
3. **The client.** `client f` applies `twice f` to its own result and returns `#4` against
   `incrSpec f`, by running the known claims (`client_spec`, `Claims.known_pwp`).
4. **The closing.** `incrV`, `λ x, x + #1`, implements `incrSpec incrV`: each call takes a pure
   step into the judgment against `incrSpec incrV ∪ ∅` (`incr_step`). So that judgment is one
   against the empty specification (`client_closed`, `CallSpec.pwp_close`), to which adequacy
   applies: from the empty heap the client of `incrV` is safe and returns `#4`
   (`client_safe`, `pwp_adequacy_heap`). -/

noncomputable section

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

/-! ## The operation and the stored code -/

/-- **The specification of the operation `f`**: a call `f #n` returns `#(n + 1)`. -/
abbrev incrSpec (f : Val) : CallSpec PROP Nm Exp Val :=
  CallSpec.triples (fun _ : Int => emp) (fun n => hl(v(&f) #n)) (fun _ => NSet.empty)
    fun n v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝)

/-- The stored code: `f` applied twice. -/
def twice (f : Val) : Val := hl_val(λ x, v(&f) (v(&f) x))

/-- **The claims**: the claim `n` is about `twice f #n`, at the mask `E`, with the postcondition
`#(n + 2)`. The decoder is `d` at every knowledge. -/
abbrev claims (d : K → PROP) (E : NSet Nm) (f : Val) : Claims PROP Nm K Exp Val Int where
  dec _ := d
  mask _ := E
  expr n := hl(v(&(twice f)) #n)
  post _ n v := iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)

/-- **The stored code against an operation that asks for a token**: against a specification of
`f` whose call `f #n` asks for the token `P n` at a mask that contains `M`, `twice f #n` returns
`#(n + 2)` from the tokens of its two calls, by the β-step and the two calls
(`CallSpec.gwp_call_le`). -/
theorem twice_spec_of (P : Int → PROP) {M : NSet Nm} (hM : NSet.Subset M E) (f : Val) (n : Int) :
    P n ∗ P (n + 1) ⊢ pwp S d (CallSpec.triples P (fun n => hl(v(&f) #n)) (fun _ => M)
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
  · ipureintro; exact ⟨rfl, hM, rfl⟩
  iintro %v %hv
  subst hv
  iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
  iexists n + 1
  isplitl [H₂]
  · iexact H₂
  isplitr
  · ipureintro; exact ⟨rfl, hM, rfl⟩
  iintro %v %hv
  subst hv
  ipureintro
  rw [Int.add_assoc]
  rfl

/-- **The stored code against the operation**: `twice f #n` returns `#(n + 2)` against
`incrSpec f`. -/
theorem twice_spec (f : Val) (n : Int) :
    ⊢ pwp S d (incrSpec f) ⊥ E hl(v(&(twice f)) #n)
        (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) :=
  emp_sep.2.trans (twice_spec_of (fun _ => emp) (NSet.empty_subset _) f n)

/-- **The claims are known**: the plain weakest precondition of the claim `n`, an ordinary weakest
precondition against `incrSpec f`, holds at every global knowledge (`Claims.known_of_plain`). -/
theorem twice_known (f : Val) (n : Int) : ⊢ (claims d E f).known S (incrSpec f) n :=
  Claims.known_of_plain fun _ _ => twice_spec f n

/-! ## The client -/

/-- The client: `twice f` applied to its own result, from `#0`. -/
def client (f : Val) : Exp := hl(v(&(twice f)) (v(&(twice f)) #0))

/-- **The client runs the stored code** against the specification of `f`: each application of
`twice f` is a known claim, which runs (`Claims.known_pwp`). -/
theorem client_spec (f : Val) :
    ⊢ pwp S d (incrSpec f) ⊥ E (client f) (fun v => iprop(⌜v = hl_val(#4)⌝)) := by
  unfold client
  hl_bind
  iapply gwp_wand
  isplitl []
  · iapply Claims.known_pwp (A := claims d E f) (S := S) (J := incrSpec f) (c := 0)
    iapply twice_known f 0
  · iintro %v %hv
    obtain rfl : v = hl_val(#(2 : Int)) := hv
    iapply gwp_wand
    isplitl []
    · iapply Claims.known_pwp (A := claims d E f) (S := S) (J := incrSpec f) (c := 2)
      iapply twice_known f 2
    · iintro %v %hv
      ipureintro
      exact hv

/-! ## The closing -/

/-- The implementation of the operation: `λ x, x + #1`. -/
def incrV : Val := hl_val(λ x, x + #1)

/-- **The implementation meets the specification**: each call `incrV #n` takes a pure step into
the judgment against `incrSpec incrV ∪ ∅`, where it returns `#(n + 1)`. -/
theorem incr_step (E' : NSet Nm) (e : Exp) (Q : Val → PROP) :
    (incrSpec incrV).spec (fun a => pwp S d (incrSpec incrV ∪ ∅) ⊥ a.1 a.2.1 a.2.2) E' e Q ⊢
      wpStep S d ∅ (fun a => pwp S d (incrSpec incrV ∪ ∅) ⊥ a.1 a.2.1 a.2.2) (E', e, Q) := by
  iintro ⟨%n, -, %he, HQ⟩
  obtain ⟨rfl, -, -⟩ := he
  iapply wpPre_wpStep
  iapply wpPre_pure_step (e₂ := hl(#n + #1))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
  hl_pures
  hl_value
  iapply HQ
  ipureintro; rfl

/-- **The client of `incrV`, closed**: its judgment against `incrSpec incrV` is one against the
empty specification (`CallSpec.pwp_close`). -/
theorem client_closed :
    ⊢ pwp S d ∅ ⊥ E (client incrV) (fun v => iprop(⌜v = hl_val(#4)⌝)) :=
  (client_spec incrV).trans <| (gwp_mono_iface CallSpec.le_union_left).trans <|
    CallSpec.pwp_close incr_step

/-- **Adequacy**: from the empty heap no thread of the client of `incrV` is ever stuck, and if the
main thread returns, it returns `#4` (`pwp_adequacy_noNames`, at the natural ranks). -/
theorem client_safe (es' : List Exp) (σ' : State)
    (hsteps : ([client incrV], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#4)) :=
  pwp_adequacy_noNames (I := Nat) client_closed es' σ' hsteps

end Knowledge.Ambient
end NoStepIndex

end
