import NoStepIndex.ProgramLogic.Knowledge.Positions
import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.HeapLang.Adequacy

/-! # Two parts that call each other

`even` and `odd` on the integers, in two parts, each calling the other through the function it
is given: `evenV o #n` returns `true` at `0` and calls `o evenV #(n - 1)` otherwise; `oddV`
likewise with `false`. On a negative integer neither returns: the specifications are partial.

1. **What a part exports.** Against every interface that contains the calls of the other part
   (`parSpec`), from any tokens, its code takes a step of the program and then runs against that
   interface (`even_spec`, `odd_spec`). Neither mentions the code of the other.
2. **Linked as operations.** The two specifications are closed together
   (`CallSpec.pwp_close_union`, `parity_close`): `evenV oddV #10` returns `true` against the
   empty specification (`ten_closed`), safe from the empty heap (`ten_safe`).
3. **Linked as claims of one family.** At a knowledge, the calls of the other part from its
   claims are runs of the licence (`parSpec_le_iface`), so each part gives the validity of its
   own claims (`Claims.valid_of_subWorld`, `even_valid`, `odd_valid`), and coinduction over the
   family knows them all (`Claims.known_coind_map`, `parity_known`; `nine_safe`). -/

noncomputable section

namespace NoStepIndex
namespace Knowledge.Mutual
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State Binder ECtxItem)
open ToVal (ofVal)
open HeapLangNotation

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {E : NSet Nm}

/-! ## The two parts -/

/-- `n` is even. -/
def isEven (n : Int) : Bool := decide (n % 2 = 0)

/-- `n` is odd. -/
def isOdd (n : Int) : Bool := decide (n % 2 = 1)

/-- The code of `even`, given the function `o` that computes `odd`. -/
def evenV : Val := hl_val(rec f o n := if n = #0 then #true else o f (n - #1))

/-- The code of `odd`, given the function `o` that computes `even`. -/
def oddV : Val := hl_val(rec f o n := if n = #0 then #false else o f (n - #1))

/-- The first step of a call `f g #n` of a function of two arguments: the β-step of `f g`. -/
theorem app2_step {f g : Val} {n : Int} {f' x : Binder} {body : Exp}
    (hf : f = .rec_ f' x body) :
    hl(v(&f) v(&g) #n) -ᵖ-> Exp.app ((body.subst f' f).subst x g) hl(#n) := by
  subst hf
  haveI := ((Reshape.base (e := hl(v(&(Val.rec_ f' x body)) v(&g)))).item
    (Ki := .appL hl_val(#n))).context
  exact PureExec.one_step (hp := Language.pureExec_fill (ECtxItem.fill (.appL hl_val(#n)))
    HeapLang.instPureExecBeta) trivial

/-- **The specification of the calls of a part**: a call `f g #n`, from the token `T n`, returns
`#(p n)`. -/
abbrev parSpec (T : Int → PROP) (f g : Val) (p : Int → Bool) : CallSpec PROP Nm Exp Val where
  spec _ _ e Q := iprop(∃ n : Int, ⌜e = hl(v(&f) v(&g) #n)⌝ ∗ T n ∗ Q hl_val(#(p n)))
  mono _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ := by
    iintro ⟨⟨%n, %he, HT, HQ⟩, HQ'⟩
    iexists n
    isplitr
    · ipureintro; exact he
    isplitl [HT]
    · iexact HT
    · iapply HQ'
      iexact HQ
  not_value _ _ _ _ := by
    iintro ⟨%n, %he, -⟩
    ipureintro; subst he; rfl
  mask_mono _ _ _ _ _ _ := .rfl

/-- **The step of a part**, for both: against every interface `J'` that contains the calls
`o fv #m` from the tokens `T m` with the results `#(q m)`, a call `fv o #n` of a function of the
shape of `evenV` takes a step of the program and then returns `#(p n)`, from the token of its call
at `n - 1`. -/
theorem part_spec {fv : Val} {b : Bool} {p q : Int → Bool}
    (hf : fv = hl_val(rec f o n := if n = #0 then #b else o f (n - #1))) (h0 : p 0 = b)
    (hpq : ∀ n, q (n - 1) = p n) (T : Int → PROP) (o : Val) {J' : CallSpec PROP Nm Exp Val}
    (hJ : parSpec T o fv q ≤ J') (n : Int) (Q : Val → PROP) :
    T (n - 1) ∗ Q hl_val(#(p n)) ⊢
      wpStep S d ∅ (fun a => pwp S d J' ⊥ a.1 a.2.1 a.2.2) (E, hl(v(&fv) v(&o) #n), Q) := by
  subst hf
  iintro ⟨HT, HQ⟩
  iapply wpPre_wpStep
  iapply wpPre_pure_step (app2_step rfl)
  dsimp only
  hl_norm
  hl_pures
  by_cases hn : n = 0
  · isimp only [show decide (n = 0) = true from decide_eq_true hn]
    hl_pures
    hl_value
    subst hn
    rw [h0]
    iexact HQ
  · isimp only [show decide (n = 0) = false from decide_eq_false hn]
    hl_pures
    iapply CallSpec.gwp_call_le hJ
    iexists n - 1
    isplitr
    · ipureintro; rfl
    isplitl [HT]
    · iexact HT
    · rw [hpq n]
      iexact HQ

/-- **The part `even`**: against every interface that contains the calls `o evenV #m` of `odd`,
from any tokens, a call `evenV o #n` takes a step and returns `#(isEven n)`. -/
theorem even_spec (T : Int → PROP) (o : Val) {J' : CallSpec PROP Nm Exp Val}
    (hJ : parSpec T o evenV isOdd ≤ J') (n : Int) (Q : Val → PROP) :
    T (n - 1) ∗ Q hl_val(#(isEven n)) ⊢
      wpStep S d ∅ (fun a => pwp S d J' ⊥ a.1 a.2.1 a.2.2) (E, hl(v(&evenV) v(&o) #n), Q) :=
  part_spec rfl rfl (fun _ => decide_eq_decide.2 (by omega)) T o hJ n Q

/-- **The part `odd`**, as `even_spec`. -/
theorem odd_spec (T : Int → PROP) (o : Val) {J' : CallSpec PROP Nm Exp Val}
    (hJ : parSpec T o oddV isEven ≤ J') (n : Int) (Q : Val → PROP) :
    T (n - 1) ∗ Q hl_val(#(isOdd n)) ⊢
      wpStep S d ∅ (fun a => pwp S d J' ⊥ a.1 a.2.1 a.2.2) (E, hl(v(&oddV) v(&o) #n), Q) :=
  part_spec rfl rfl (fun _ => decide_eq_decide.2 (by omega)) T o hJ n Q

/-! ## Linked as operations -/

/-- The calls of `even`, with no token. -/
abbrev evenSpec : CallSpec PROP Nm Exp Val := parSpec (fun _ => emp) evenV oddV isEven

/-- The calls of `odd`, with no token. -/
abbrev oddSpec : CallSpec PROP Nm Exp Val := parSpec (fun _ => emp) oddV evenV isOdd

/-- **The two parts, closed together** (`CallSpec.pwp_close_union`): each call takes the step of
its part, into the judgment against both specifications. -/
theorem parity_close {J : CallSpec PROP Nm Exp Val} {E' : NSet Nm} {e : Exp} {Φ : Val → PROP} :
    pwp S d (evenSpec ∪ oddSpec ∪ J) ⊥ E' e Φ ⊢ pwp S d J ⊥ E' e Φ :=
  CallSpec.pwp_close_union
    (fun _ _ _ => by
      iintro ⟨%n, %he, HT, HQ⟩
      subst he
      iapply wpStep_mono_iface (CallSpec.empty_le J)
      iapply even_spec _ oddV (CallSpec.le_trans CallSpec.le_union_right CallSpec.le_union_left)
      isplitl [HT] <;> iassumption)
    (fun _ _ _ => by
      iintro ⟨%n, %he, HT, HQ⟩
      subst he
      iapply wpStep_mono_iface (CallSpec.empty_le _)
      iapply odd_spec _ evenV (CallSpec.le_trans CallSpec.le_union_left CallSpec.le_union_left)
      isplitl [HT] <;> iassumption)

/-- **`even 10`, closed**: a call of `evenSpec` returns `true`, against the empty specification
(`parity_close`). -/
theorem ten_closed : ⊢ pwp S d ∅ ⊥ E hl(v(&evenV) v(&oddV) #(10 : Int))
    (fun v => iprop(⌜v = hl_val(#true)⌝)) := by
  refine Entails.trans ?_ parity_close
  iintro -
  iapply CallSpec.gwp_call_le (CallSpec.le_trans CallSpec.le_union_left CallSpec.le_union_left)
  iexists 10
  isplitr
  · ipureintro; rfl
  isplitr
  · iempintro
  · ipureintro
    rfl

/-- **Adequacy**: from the empty heap no thread of `evenV oddV #10` is ever stuck, and if the main
thread returns, it returns `true` (`pwp_adequacy_heap`). -/
theorem ten_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&evenV) v(&oddV) #(10 : Int))], (default : State)) -·->ₜₚ*
      (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → v = hl_val(#true)) :=
  pwp_adequacy_heap (I := Nat) (G := Unit) (GF := Over NoNames RegF) (S := NSet.univ)
    (d := dec noNamesDec) ten_closed es' σ' hsteps

/-! ## Linked as claims of one family -/

/-- The claims of the two parts. -/
inductive Claim where
  /-- The call `evenV oddV #n`. -/
  | even (n : Int)
  /-- The call `oddV evenV #n`. -/
  | odd (n : Int)

/-- **The family**: `even n` about `evenV oddV #n`, with the postcondition `#(isEven n)`, and
`odd n` about `oddV evenV #n`, with the postcondition `#(isOdd n)`, at the empty mask. The
decoder is `d` at every knowledge. -/
abbrev parity (d : K → PROP) : Claims PROP Nm K Exp Val Claim where
  dec _ := d
  mask _ := NSet.empty
  expr
    | .even n => hl(v(&evenV) v(&oddV) #n)
    | .odd n => hl(v(&oddV) v(&evenV) #n)
  post _
    | .even n, v => iprop(⌜v = hl_val(#(isEven n))⌝)
    | .odd n, v => iprop(⌜v = hl_val(#(isOdd n))⌝)

omit [BIUpdate PROP] [Registry PROP Nm K] [HeapG PROP Loc (Option Val)] in
/-- **At a knowledge, the calls of a part from its claims are runs of the licence**: a call
`f g #n` from `G (c n)`, where `c n` is about that call with the postcondition `#(p n)`, is a
run of `c n`. -/
theorem parSpec_le_iface {J : CallSpec PROP Nm Exp Val} (G : Claim → PROP) (f g : Val)
    (p : Int → Bool) (c : Int → Claim)
    (he : ∀ n, (parity (Nm := Nm) d).expr (c n) = hl(v(&f) v(&g) #n))
    (hp : ∀ n v, (parity (Nm := Nm) d).post G (c n) v = iprop(⌜v = hl_val(#(p n))⌝)) :
    parSpec (fun n => G (c n)) f g p ≤ (parity d).iface J G := by
  refine CallSpec.le_trans (fun _ E' _ _ => ?_) CallSpec.le_union_left
  rw [Claims.runSpec_spec]
  iintro ⟨%n, %h, HG, HQ⟩
  subst h
  iexists c n
  isplitl [HG]
  · iexact HG
  isplitr
  · ipureintro; exact ⟨he n, NSet.empty_subset E', rfl⟩
  · iintro %v Hv
    rw [hp n v]
    ipure Hv
    subst Hv
    iexact HQ

/-- **The validity of the claims of `even`**, at every knowledge `G`, from the claims of `odd`
in `G` (`even_spec` at the tokens `G (odd m)`, then `Claims.valid_of_subWorld`). -/
theorem even_valid {J : CallSpec PROP Nm Exp Val} (G : Claim → PROP) (n : Int) :
    G (.odd (n - 1)) ⊢ (parity d).valid S J G (.even n) :=
  (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans <|
    (even_spec (S := S) (d := d) (E := NSet.empty) (fun m => G (.odd m)) oddV
      (parSpec_le_iface (J := J) G oddV evenV isOdd Claim.odd (fun _ => rfl) fun _ _ => rfl)
      n ((parity d).post G (.even n))).trans <|
    (parity d).valid_of_subWorld (c := .even n) (SubWorld.refl S d) (CallSpec.empty_le _)
      (CallSpec.le_refl _) (NSet.Subset.refl _) fun _ => .rfl

/-- **The validity of the claims of `odd`**, as `even_valid`. -/
theorem odd_valid {J : CallSpec PROP Nm Exp Val} (G : Claim → PROP) (n : Int) :
    G (.even (n - 1)) ⊢ (parity d).valid S J G (.odd n) :=
  (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans <|
    (odd_spec (S := S) (d := d) (E := NSet.empty) (fun m => G (.even m)) evenV
      (parSpec_le_iface (J := J) G evenV oddV isEven Claim.even (fun _ => rfl) fun _ _ => rfl)
      n ((parity d).post G (.odd n))).trans <|
    (parity d).valid_of_subWorld (c := .odd n) (SubWorld.refl S d) (CallSpec.empty_le _)
      (CallSpec.le_refl _) (NSet.Subset.refl _) fun _ => .rfl

/-- **The two parts, linked**: every claim of `parity` is known, by coinduction over the family
(`Claims.known_coind_map`), each part giving the validity of its own claims. -/
theorem parity_known {J : CallSpec PROP Nm Exp Val} (c : Claim) :
    ⊢ (parity d).known S J c :=
  Claims.known_coind_map (X := fun _ => emp) id (fun G _ hX c => match c with
    | .even n => (hX (.odd (n - 1))).trans (even_valid G n)
    | .odd n => (hX (.even (n - 1))).trans (odd_valid G n)) c

/-- **`odd 9`, closed**: the known claim runs against the empty specification
(`Claims.known_pwp`). -/
theorem nine_closed : ⊢ pwp S d ∅ ⊥ E hl(v(&oddV) v(&evenV) #(9 : Int))
    (fun v => iprop(⌜v = hl_val(#true)⌝)) :=
  (parity_known (S := S) (d := d) (J := ∅) (.odd 9)).trans <|
    Claims.known_pwp.trans (gwp_mask_mono (NSet.empty_subset E))

/-- **Adequacy**: from the empty heap no thread of `oddV evenV #9` is ever stuck, and if the main
thread returns, it returns `true`. -/
theorem nine_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&oddV) v(&evenV) #(9 : Int))], (default : State)) -·->ₜₚ*
      (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → v = hl_val(#true)) :=
  pwp_adequacy_heap (I := Nat) (G := Unit) (GF := Over NoNames RegF) (S := NSet.univ)
    (d := dec noNamesDec) nine_closed es' σ' hsteps

end Knowledge.Mutual
end NoStepIndex

end
