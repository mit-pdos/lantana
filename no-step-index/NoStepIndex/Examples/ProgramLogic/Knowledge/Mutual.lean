module

public import NoStepIndex.ProgramLogic.Knowledge.Positions
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Examples.Model.Ranks.Naturals

/-! # Two parts that call each other

`even` and `odd` on the integers, in two parts, each calling the other through the function it is
given; on a negative integer neither returns, so the specifications are partial. Each part
exports a specification against every call specification that contains the calls of the other,
from any tokens (`even_spec`, `odd_spec`). They are linked twice (`docs/two-foundations.md` §3): as
operations, closed together (`CallSpec.pwp_close_union`, `ten_safe`), and as claims of one family,
where each part gives the validity of its own claims and coinduction knows them all
(`Claims.known_cofix_map`, `parity_known`, `nine_safe`). -/

@[expose] public noncomputable section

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

/-- The program `even`, given the function `o` that computes `odd`. -/
def even : Val := hl_val(rec f o n := if n = #0 then #true else o f (n - #1))

/-- The program `odd`, given the function `o` that computes `even`. -/
def odd : Val := hl_val(rec f o n := if n = #0 then #false else o f (n - #1))

/-- The specification of the calls of a part: a call `f g #n`, from the token `tok n`, returns
`#(p n)`. -/
abbrev partSpec (tok : Int → PROP) (f g : Val) (p : Int → Bool) : CallSpec PROP Nm Exp Val :=
  CallSpec.triples tok (fun n => hl(v(&f) v(&g) #n)) (fun _ => NSet.empty)
    fun n v => iprop(⌜v = hl_val(#(p n))⌝)

/-- The step of a part, for both: against every call specification that contains the calls
`o fv #m`, a call `fv o #n` of a function of the shape of `even` takes a step of the program and
then returns `#(p n)`, from the token of its call at `n - 1`. -/
theorem part_spec {fv : Val} {b : Bool} {p q : Int → Bool}
    (hf : fv = hl_val(rec f o n := if n = #0 then #b else o f (n - #1))) (h0 : p 0 = b)
    (hpq : ∀ n, q (n - 1) = p n) (tok : Int → PROP) (o : Val) {J : CallSpec PROP Nm Exp Val}
    (hJ : partSpec tok o fv q ≤ J) (n : Int) (Φ : Val → PROP) :
    tok (n - 1) ∗ Φ hl_val(#(p n)) ⊢
      wpStep S d ∅ (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, hl(v(&fv) v(&o) #n), Φ) := by
  subst hf
  iintro ⟨Htok, HΦ⟩
  iapply wpPre_wpStep
  iapply wpPre_pure_step (pure_step_app2 rfl)
  dsimp only
  hl_norm
  hl_pures
  by_cases hn : n = 0
  · isimp only [show decide (n = 0) = true from decide_eq_true hn]
    hl_pures
    hl_value
    subst hn
    rw [h0]
    iexact HΦ
  · isimp only [show decide (n = 0) = false from decide_eq_false hn]
    hl_pures
    iapply CallSpec.gwp_call_le hJ
    iexists n - 1
    isplitl [Htok]
    · iexact Htok
    isplitr
    · ipureintro; exact ⟨rfl, NSet.empty_subset _, rfl⟩
    · iintro %v %hv
      subst hv
      rw [hpq n]
      iexact HΦ

theorem even_spec (tok : Int → PROP) (o : Val) {J : CallSpec PROP Nm Exp Val}
    (hJ : partSpec tok o even isOdd ≤ J) (n : Int) (Φ : Val → PROP) :
    tok (n - 1) ∗ Φ hl_val(#(isEven n)) ⊢
      wpStep S d ∅ (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, hl(v(&even) v(&o) #n), Φ) :=
  part_spec rfl rfl (fun _ => decide_eq_decide.2 (by omega)) tok o hJ n Φ

theorem odd_spec (tok : Int → PROP) (o : Val) {J : CallSpec PROP Nm Exp Val}
    (hJ : partSpec tok o odd isEven ≤ J) (n : Int) (Φ : Val → PROP) :
    tok (n - 1) ∗ Φ hl_val(#(isOdd n)) ⊢
      wpStep S d ∅ (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, hl(v(&odd) v(&o) #n), Φ) :=
  part_spec rfl rfl (fun _ => decide_eq_decide.2 (by omega)) tok o hJ n Φ

/-! ## Linked as operations -/

/-- The calls of `even`, with no token. -/
abbrev evenSpec : CallSpec PROP Nm Exp Val := partSpec (fun _ => emp) even odd isEven

/-- The calls of `odd`, with no token. -/
abbrev oddSpec : CallSpec PROP Nm Exp Val := partSpec (fun _ => emp) odd even isOdd

/-- The two parts, closed together (`CallSpec.pwp_close_union`). -/
theorem parity_close {J : CallSpec PROP Nm Exp Val} {E' : NSet Nm} {e : Exp} {Φ : Val → PROP} :
    pwp S d (evenSpec ∪ oddSpec ∪ J) ⊥ E' e Φ ⊢ pwp S d J ⊥ E' e Φ :=
  CallSpec.pwp_close_union
    (fun _ _ _ => by
      iintro ⟨%n, Htok, %he, HQ⟩
      obtain ⟨rfl, -, -⟩ := he
      iapply wpStep_mono_callSpec (CallSpec.empty_le J)
      iapply even_spec _ odd (CallSpec.le_trans CallSpec.le_union_right CallSpec.le_union_left)
      isplitl [Htok]
      · iexact Htok
      · iapply HQ
        ipureintro; rfl)
    (fun _ _ _ => by
      iintro ⟨%n, Htok, %he, HQ⟩
      obtain ⟨rfl, -, -⟩ := he
      iapply wpStep_mono_callSpec (CallSpec.empty_le _)
      iapply odd_spec _ even (CallSpec.le_trans CallSpec.le_union_left CallSpec.le_union_left)
      isplitl [Htok]
      · iexact Htok
      · iapply HQ
        ipureintro; rfl)

theorem ten_closed : ⊢ pwp S d ∅ ⊥ E hl(v(&even) v(&odd) #(10 : Int))
    (fun v => iprop(⌜v = hl_val(#true)⌝)) := by
  refine Entails.trans ?_ parity_close
  iintro -
  iapply CallSpec.gwp_call_le (CallSpec.le_trans CallSpec.le_union_left CallSpec.le_union_left)
  iexists 10
  isplitl []
  · iempintro
  isplitr
  · ipureintro; exact ⟨rfl, NSet.empty_subset _, rfl⟩
  · iintro %v %hv
    ipureintro
    subst hv
    rfl

/-- From the empty heap no thread of `even odd #10` is stuck, and if the main thread returns,
it returns `true` (`pwp_adequacy_nativeOnly`). -/
theorem ten_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&even) v(&odd) #(10 : Int))], (default : State)) -·->ₜₚ*
      (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → v = hl_val(#true)) :=
  pwp_adequacy_nativeOnly (I := Nat) ten_closed es' σ' hsteps

/-! ## Linked as claims of one family -/

/-- The claims of the two parts. -/
inductive Claim where
  /-- The call `even odd #n`. -/
  | even (n : Int)
  /-- The call `odd even #n`. -/
  | odd (n : Int)

/-- The family: `even n` about `even odd #n`, with the postcondition `#(isEven n)`, and `odd n`
about `odd even #n`, with `#(isOdd n)`, at the empty mask. The decoder is `d` at every
knowledge. -/
abbrev parity (d : K → PROP) : Claims PROP Nm K Exp Val Claim where
  dec _ := d
  mask _ := NSet.empty
  expr
    | .even n => hl(v(&even) v(&odd) #n)
    | .odd n => hl(v(&odd) v(&even) #n)
  post _
    | .even n, v => iprop(⌜v = hl_val(#(isEven n))⌝)
    | .odd n, v => iprop(⌜v = hl_val(#(isOdd n))⌝)

omit [BIUpdate PROP] [Registry PROP Nm K] [HeapG PROP Loc (Option Val)] in
/-- At a knowledge, a call `f g #n` from `G (ι n)`, where `ι n` is about that call, is a run of
the licence. -/
theorem partSpec_le_relative {J : CallSpec PROP Nm Exp Val} (G : Claim → PROP) (f g : Val)
    (p : Int → Bool) (ι : Int → Claim)
    (he : ∀ n, (parity (Nm := Nm) d).expr (ι n) = hl(v(&f) v(&g) #n))
    (hp : ∀ n v, (parity (Nm := Nm) d).post G (ι n) v = iprop(⌜v = hl_val(#(p n))⌝)) :
    partSpec (fun n => G (ι n)) f g p ≤ (parity d).relative J G := by
  refine CallSpec.le_trans (fun _ E' _ _ => ?_) CallSpec.le_union_left
  rw [Claims.licence_spec]
  iintro ⟨%n, HG, %h, HQ⟩
  iexists ι n
  isplitl [HG]
  · iexact HG
  isplitr
  · ipureintro; exact ⟨(he n).trans h.1, NSet.empty_subset E', h.2.2⟩
  · iintro %v Hv
    rw [hp n v]
    iapply HQ
    iexact Hv

theorem even_valid {J : CallSpec PROP Nm Exp Val} (G : Claim → PROP) (n : Int) :
    G (.odd (n - 1)) ⊢ (parity d).valid S J G (.even n) :=
  (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans <|
    (even_spec (S := S) (E := NSet.empty) (fun m => G (.odd m)) odd
      (partSpec_le_relative (J := J) G odd even isOdd Claim.odd (fun _ => rfl) fun _ _ => rfl)
      n ((parity d).post G (.even n))).trans <|
    (parity d).valid_of_fupdLe (c := .even n) (FUpdLe.refl S d) (CallSpec.empty_le _)
      (CallSpec.le_refl _) (NSet.Subset.refl _) fun _ => .rfl

theorem odd_valid {J : CallSpec PROP Nm Exp Val} (G : Claim → PROP) (n : Int) :
    G (.even (n - 1)) ⊢ (parity d).valid S J G (.odd n) :=
  (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans <|
    (odd_spec (S := S) (E := NSet.empty) (fun m => G (.even m)) even
      (partSpec_le_relative (J := J) G even odd isEven Claim.even (fun _ => rfl) fun _ _ => rfl)
      n ((parity d).post G (.odd n))).trans <|
    (parity d).valid_of_fupdLe (c := .odd n) (FUpdLe.refl S d) (CallSpec.empty_le _)
      (CallSpec.le_refl _) (NSet.Subset.refl _) fun _ => .rfl

/-- The two parts, linked: every claim of `parity` is known, by coinduction over the family
(`Claims.known_cofix_map`). -/
theorem parity_known {J : CallSpec PROP Nm Exp Val} (c : Claim) :
    ⊢ (parity d).known S J c :=
  Claims.known_cofix_map (P := fun _ => emp) id (fun G _ hP c => match c with
    | .even n => (hP (.odd (n - 1))).trans (even_valid G n)
    | .odd n => (hP (.even (n - 1))).trans (odd_valid G n)) c

theorem nine_closed : ⊢ pwp S d ∅ ⊥ E hl(v(&odd) v(&even) #(9 : Int))
    (fun v => iprop(⌜v = hl_val(#true)⌝)) :=
  (parity_known (S := S) (J := ∅) (.odd 9)).trans <|
    Claims.known_plain.trans (gwp_mask_mono (NSet.empty_subset E))

/-- From the empty heap no thread of `odd even #9` is stuck, and if the main thread returns, it
returns `true` (`pwp_adequacy_nativeOnly`). -/
theorem nine_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&odd) v(&even) #(9 : Int))], (default : State)) -·->ₜₚ*
      (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → v = hl_val(#true)) :=
  pwp_adequacy_nativeOnly (I := Nat) nine_closed es' σ' hsteps

end Knowledge.Mutual
end NoStepIndex

end
