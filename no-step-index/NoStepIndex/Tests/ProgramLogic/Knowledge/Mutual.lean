module

public import NoStepIndex.ProgramLogic.Knowledge.Positions
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy

/-! # Two parts that call each other

A test of the closing of two call specifications that call each other (`CallSpec.pwp_close_union`)
and of coinduction for a family of claims of the tower (`Claims.known_cofix_map`). `even` and `odd`
on the integers, in two parts, each calling the other through the function it is given; on a
negative integer neither returns, so the specifications are partial. Each part exports a
specification against every call specification that contains the calls of the other, from any tokens
(`even_spec`, `odd_spec`). They are linked twice (`docs/two-foundations.md` §3): as operations,
closed together (`CallSpec.pwp_close_union`, `ten_safe`), and as claims of one family, where each
part gives the validity of its own claims and coinduction knows them all (`Claims.known_cofix_map`,
`parity_known`, `nine_safe`). Each statement holds under every bound and at every decoder; adequacy
takes the closed programs under the top. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Knowledge.Mutual
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State Binder ECtxItem)
open ToVal (ofVal)
open HeapLangNotation Ordinals

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapIn Loc (Option Val) B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF} {E : NSet Name}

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
abbrev partSpec (tok : Int → iProp B GF) (f g : Val) (p : Int → Bool) :
    CallSpec B GF Exp Val :=
  CallSpec.triples tok (fun n => hl(v(&f) v(&g) #n)) (fun _ => ∅)
    fun n v => iprop(⌜v = hl_val(#(p n))⌝)

/-- The step of a part, for both: against every call specification that contains the calls
`o fv #m`, a call `fv o #n` of a function of the shape of `even` takes a step of the program and
then returns `#(p n)`, from the token of its call at `n - 1`. -/
theorem part_spec {fv : Val} {b : Bool} {p q : Int → Bool}
    (hf : fv = hl_val(rec f o n := if n = #0 then #b else o f (n - #1))) (h0 : p 0 = b)
    (hpq : ∀ n, q (n - 1) = p n) (tok : Int → iProp B GF) (o : Val)
    {J : CallSpec B GF Exp Val} (hJ : partSpec tok o fv q ≤ J) (n : Int)
    (Φ : Val → iProp B GF) :
    tok (n - 1) ∗ Φ hl_val(#(p n)) ⊢
      wpStep β d ∅ (pwpConf β d J ⊥) (E, hl(v(&fv) v(&o) #n), Φ) := by
  subst hf
  iintro ⟨Htok, HΦ⟩
  iapply wpPre_wpStep
  iapply wpPre_pure_step (pure_step_app2 rfl)
  dsimp only [pwpConf, gwpConf]
  wp_expr_simp
  wp_pures
  by_cases hn : n = 0
  · isimp only [show decide (n = 0) = true from decide_eq_true hn]
    wp_pures
    subst hn
    rw [h0]
    iexact HΦ
  · isimp only [show decide (n = 0) = false from decide_eq_false hn]
    wp_pures
    iapply CallSpec.gwp_call_le hJ
    iexists n - 1
    iframe Htok
    isplitr
    · ipureintro; exact ⟨rfl, empty_subset, rfl⟩
    · iintro %v %hv
      subst hv
      rw [hpq n]
      iexact HΦ

theorem even_spec (tok : Int → iProp B GF) (o : Val) {J : CallSpec B GF Exp Val}
    (hJ : partSpec tok o even isOdd ≤ J) (n : Int) (Φ : Val → iProp B GF) :
    tok (n - 1) ∗ Φ hl_val(#(isEven n)) ⊢
      wpStep β d ∅ (pwpConf β d J ⊥) (E, hl(v(&even) v(&o) #n), Φ) :=
  part_spec rfl rfl (fun _ => decide_eq_decide.2 (by omega)) tok o hJ n Φ

theorem odd_spec (tok : Int → iProp B GF) (o : Val) {J : CallSpec B GF Exp Val}
    (hJ : partSpec tok o odd isEven ≤ J) (n : Int) (Φ : Val → iProp B GF) :
    tok (n - 1) ∗ Φ hl_val(#(isOdd n)) ⊢
      wpStep β d ∅ (pwpConf β d J ⊥) (E, hl(v(&odd) v(&o) #n), Φ) :=
  part_spec rfl rfl (fun _ => decide_eq_decide.2 (by omega)) tok o hJ n Φ

/-! ## Linked as operations -/

/-- The calls of `even`, with no token. -/
abbrev evenSpec : CallSpec B GF Exp Val := partSpec (fun _ => emp) even odd isEven

/-- The calls of `odd`, with no token. -/
abbrev oddSpec : CallSpec B GF Exp Val := partSpec (fun _ => emp) odd even isOdd

/-- The two parts, closed together (`CallSpec.pwp_close_union`). -/
theorem parity_close {J : CallSpec B GF Exp Val} {E' : NSet Name} {e : Exp}
    {Φ : Val → iProp B GF} :
    pwp β d (evenSpec ∪ oddSpec ∪ J) ⊥ E' e Φ ⊢ pwp β d J ⊥ E' e Φ :=
  CallSpec.pwp_close_union
    (fun _ _ _ => by
      iintro ⟨%n, Htok, %he, HQ⟩
      obtain ⟨rfl, -, -⟩ := he
      iapply wpStep_mono_callSpec (CallSpec.empty_le J)
      iapply even_spec _ odd (CallSpec.le_trans CallSpec.le_union_right CallSpec.le_union_left)
      iframe Htok
      iapply HQ
      ipureintro; rfl)
    (fun _ _ _ => by
      iintro ⟨%n, Htok, %he, HQ⟩
      obtain ⟨rfl, -, -⟩ := he
      iapply wpStep_mono_callSpec (CallSpec.empty_le _)
      iapply odd_spec _ even (CallSpec.le_trans CallSpec.le_union_left CallSpec.le_union_left)
      iframe Htok
      iapply HQ
      ipureintro; rfl)

theorem ten_closed : ⊢ pwp β d ∅ ⊥ E hl(v(&even) v(&odd) #(10 : Int))
    (fun v => iprop(⌜v = hl_val(#true)⌝)) := by
  refine Entails.trans ?_ parity_close
  iintro -
  iapply CallSpec.gwp_call_le (CallSpec.le_trans CallSpec.le_union_left CallSpec.le_union_left)
  iexists 10
  isplitl []
  · iempintro
  isplitr
  · ipureintro; exact ⟨rfl, empty_subset, rfl⟩
  · iintro %v %hv
    ipureintro
    subst hv
    rfl

/-- From every state no thread of `even odd #10` is stuck, and if the main thread returns, it
returns `true` (`pwp_adequacy_heap`, at the world with native labels only). -/
theorem ten_safe (σ : State) :
    Adequate hl(v(&even) v(&odd) #(10 : Int)) σ (fun v => v = hl_val(#true)) :=
  pwp_adequacy_heap (M := Unit) (GF := Over NativeOnly RegF) (d := dec nativeOnlyInterp) (β := ⊤)
    ten_closed

/-! ## Linked as claims of one family -/

/-- The claims of the two parts. -/
inductive Claim where
  /-- The call `even odd #n`. -/
  | even (n : Int)
  /-- The call `odd even #n`. -/
  | odd (n : Int)

/-- The family: `even n` about `even odd #n`, with the postcondition `#(isEven n)`, and `odd n`
about `odd even #n`, with `#(isOdd n)`, both with no precondition, at the empty mask. The decoder
is `d` at every knowledge. -/
abbrev parity (d : Label Ordinal.{0} B GF U → iProp B GF) : Claims B GF U Exp Val Claim where
  dec _ := d
  mask _ := ∅
  expr
    | .even n => hl(v(&even) v(&odd) #n)
    | .odd n => hl(v(&odd) v(&even) #n)
  pre _ _ := iprop(True)
  post _
    | .even n, v => iprop(⌜v = hl_val(#(isEven n))⌝)
    | .odd n, v => iprop(⌜v = hl_val(#(isOdd n))⌝)

omit [InvIn GF U] [HeapIn Loc (Option Val) B] in
/-- At a knowledge, a call `f g #n` from `G (ι n)`, where `ι n` is about that call, is a run of
the licence. -/
theorem partSpec_le_relative {J : CallSpec B GF Exp Val} (G : Claim → iProp B GF)
    (f g : Val) (p : Int → Bool) (ι : Int → Claim)
    (he : ∀ n, (parity d).expr (ι n) = hl(v(&f) v(&g) #n))
    (hp : ∀ n v, (parity d).post G (ι n) v = iprop(⌜v = hl_val(#(p n))⌝)) :
    partSpec (fun n => G (ι n)) f g p ≤ (parity d).relative J G := by
  refine CallSpec.le_trans (fun _ E' _ _ => ?_) CallSpec.le_union_left
  rw [Claims.licence_spec]
  iintro ⟨%n, HG, %h, HQ⟩
  iexists ι n
  iframe HG
  isplitr
  · ipureintro; exact ⟨(he n).trans h.1, empty_subset, h.2.2⟩
  isplitr
  · itrivial
  · iintro %v Hv
    rw [hp n v]
    iapply HQ $$ Hv

theorem even_valid {J : CallSpec B GF Exp Val} (G : Claim → iProp B GF) (n : Int) :
    G (.odd (n - 1)) ⊢ (parity d).valid β J G (.even n) :=
  (wand_intro <| sep_elim_left.trans <| (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans <|
    even_spec (β := β) (E := ∅) (fun m => G (.odd m)) odd
      (partSpec_le_relative (J := J) G odd even isOdd Claim.odd (fun _ => rfl) fun _ _ => rfl)
      n ((parity d).post G (.even n))).trans <|
    (parity d).valid_of_fupdLe (c := .even n) (FUpdLe.refl β d) (CallSpec.empty_le _)
      (CallSpec.le_refl _) subset_refl fun _ => .rfl

theorem odd_valid {J : CallSpec B GF Exp Val} (G : Claim → iProp B GF) (n : Int) :
    G (.even (n - 1)) ⊢ (parity d).valid β J G (.odd n) :=
  (wand_intro <| sep_elim_left.trans <| (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans <|
    odd_spec (β := β) (E := ∅) (fun m => G (.even m)) even
      (partSpec_le_relative (J := J) G even odd isEven Claim.even (fun _ => rfl) fun _ _ => rfl)
      n ((parity d).post G (.odd n))).trans <|
    (parity d).valid_of_fupdLe (c := .odd n) (FUpdLe.refl β d) (CallSpec.empty_le _)
      (CallSpec.le_refl _) subset_refl fun _ => .rfl

/-- The two parts, linked: every claim of `parity` is known, by coinduction over the family
(`Claims.known_cofix_map`). -/
theorem parity_known {J : CallSpec B GF Exp Val} (c : Claim) :
    ⊢ (parity d).known β J c :=
  Claims.known_cofix_map (P := fun _ => emp) id (fun G _ hP c => match c with
    | .even n => (hP (.odd (n - 1))).trans (even_valid G n)
    | .odd n => (hP (.even (n - 1))).trans (odd_valid G n)) c

theorem nine_closed : ⊢ pwp β d ∅ ⊥ E hl(v(&odd) v(&even) #(9 : Int))
    (fun v => iprop(⌜v = hl_val(#true)⌝)) :=
  (parity_known (β := β) (J := ∅) (.odd 9)).trans <|
    Claims.known_plain.trans <| (sep_true_mpr.trans wand_elim_left).trans
      (gwp_mask_mono empty_subset)

/-- From every state no thread of `odd even #9` is stuck, and if the main thread returns, it
returns `true` (`pwp_adequacy_heap`, at the world with native labels only). -/
theorem nine_safe (σ : State) :
    Adequate hl(v(&odd) v(&even) #(9 : Int)) σ (fun v => v = hl_val(#true)) :=
  pwp_adequacy_heap (M := Unit) (GF := Over NativeOnly RegF) (d := dec nativeOnlyInterp) (β := ⊤)
    nine_closed

end Tests.ProgramLogic.Knowledge.Mutual
end NoStepIndex

end
