import CallStudy.ParkHeap
import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! # Parked proofs under a family of claims

A family of claims takes the operations of parked proofs as its ambient call specification, so
duplicable claims (`Claims.known`) and linear parked proofs are used together. A claim may hand off
a token that its precondition gives (`known_of_handoff`), and a known claim is a parked entry that
captures nothing linear (`known_entry`). In the closed check, the consumer of `ParkHeap.lean` is a
known claim that runs itself through its own knowledge and hands off at the end.

## Main statements
`known_of_handoff`, `known_entry`, `consume_known`, `main_adequate` -/
noncomputable section
namespace NoStepIndex.CallStudy.ParkKnown
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals Park ParkCalls

/-! ## Any family of claims -/

section generic

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {K C : Type} {β β₀ : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {tk : Tokens B GF K} {interp : K → Conf B GF Expr Val → iProp B GF}
  {A : Claims B GF U Expr Val C} {c : C}

/-- A claim whose precondition gives a token and the condition of its contract is known, and so may
be duplicated: each run spends the token that its caller gives. No step of the program is needed,
as the handoff is itself the guard of the claim. -/
theorem known_of_handoff (hv : toVal (A.expr c) = none)
    (h : ∀ G, A.Generated β (calls β₀ d tk interp) G →
      A.pre G c ⊢ handoff tk interp (A.mask c, A.expr c, A.post G c)) :
    ⊢ A.known β (calls β₀ d tk interp) c := by
  refine Claims.known_intro fun G hG => ?_
  rw [Claims.valid_eq]
  iintro - Hpre
  iapply call_wpStep
  iapply CallSpec.call_intro
  rw [calls_spec]
  iframe %hv
  iexists A.mask c, A.post G c
  isplitr
  · ipureintro
    exact subset_refl
  isplitr
  · iintro %v Hv
    iapply gwp_value $$ Hv
  ileft
  iapply h G hG $$ Hpre

/-- A known claim is an entry for a contract whose condition gives its configuration and its
precondition. It is duplicable, so it can be parked any number of times. -/
theorem known_entry {φ : K} {r g : Conf B GF Expr Val → iProp B GF}
    (hw : FUpdLe β (A.dec (A.known β (calls β₀ d tk interp))) β d)
    (h : ∀ E e Φ, interp φ (E, e, Φ) ⊢ ⌜e = A.expr c ∧ A.mask c ⊆ E⌝ ∗
      A.pre (A.known β (calls β₀ d tk interp)) c ∗
        ∀ v, A.post (A.known β (calls β₀ d tk interp)) c v -∗ Φ v) :
    A.known β (calls β₀ d tk interp) c ⊢
      entry interp (gwpConf β d (calls β₀ d tk interp) r g) φ := by
  iintro Hc %x Hi
  obtain ⟨E, e, Φ⟩ := x
  icases h E e Φ $$ Hi with ⟨%he, Hpre, HΦ⟩
  obtain ⟨rfl, hE⟩ := he
  iapply Claims.known_gwp_fupdLe hw (CallSpec.le_refl _) hE
  iframe Hc Hpre HΦ

end generic

/-! ## The consumer as a known claim -/

section Proofs
open ParkHeap

variable {β : Bound Ordinal.{0}} [RankIn (Rank.zero : Ordinal.{0}) β] {tk : Tokens Base GF Val}
  [∀ n f, HasRank (tk.tok n f) (Rank.zero : Ordinal.{0})]

/-- The claims: `l` is about the consumer of the cell `l`, which returns `43`. -/
abbrev claims : Claims Base GF NativeOnly Exp Val Loc where
  dec _ := D
  mask _ := ⊤
  expr l := hl(&consume #l)
  pre _ _ := iprop(True)
  post _ _ v := iprop(⌜v = hl_val(#43)⌝)

/-- The consumer is known, by coinduction on its own knowledge in the place of `wp_cofix`: a run
that finds the cell empty runs the claim again, and one that finds a closure hands off. -/
theorem consume_known (l : Loc) : cellInv tk l ⊢ claims.known β (ops β tk) l := by
  refine claims.known_cofix_pure_step purePrimStep_beta fun G _ hself => ?_
  refine wand_intro (sep_elim_left.trans (Entails.trans ?_
    (consume_body (J := claims.relative (ops β tk) G) (g := ⊥) CallSpec.le_union_right l)))
  iintro #I
  iframe I
  iapply claims.gwp_run (c := l) CallSpec.le_union_left subset_refl rfl
  isplitl
  · iapply hself $$ I
  isplitl
  · itrivial
  · iintro %v Hv
    iexact Hv

theorem consume_wp (l : Loc) :
    cellInv tk l ⊢ pwp β D (ops β tk) ⊥ ⊤ hl(&consume #l) (fun v => iprop(⌜v = hl_val(#43)⌝)) :=
  (consume_known l).trans <| Claims.known_plain.trans <|
    (sep_emp.2.trans (sep_mono_right (pure_intro trivial))).trans wand_elim_left

end Proofs

/-- The program of `ParkHeap.lean`, whose consumer is a known claim against the operations of parked
proofs, is adequate from every state. -/
theorem main_adequate (σ : State) :
    Adequate ParkHeap.main σ (fun v => v = hl_val(#43)) :=
  ParkHeap.adequate_of (β := .rank (Rank.succ Rank.zero)) fun _ =>
    ParkHeap.main_wp_of consume_wp

end NoStepIndex.CallStudy.ParkKnown
