import CallStudy.ParkHeap
import NoStepIndex.ProgramLogic.Knowledge.Positions
import NoStepIndex.ProgramLogic.Knowledge.AtRank

/-! # Parked proofs under a family of claims

A family of claims takes the operations of parked proofs as its ambient call specification, so
duplicable claims (`Claims.known`) and linear parked proofs are used together. A claim may hand off
a token that its precondition gives (`known_of_handoff`), and a known claim is a parked entry that
captures nothing linear (`known_entry`). In the closed check, the consumer of `ParkHeap.lean` is a
known claim that runs itself through its own knowledge and hands off at the end.

## Main statements
`known_of_handoff`, `known_entry`, `callsAt`, `preservesFits_callsAt`, `consume_known`, `main_adequate` -/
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

/-! ### Storing claims at a rank

A known claim is stored in an invariant at the rank `b` when its ambient specification preserves
fitting at `b`. The specification `calls` offers no such rule, because the postcondition `Ψ` that a
call chooses, and the postconditions of the configurations at which an entry is resumed, are of any
rank. Bounding both suffices. -/

/-- `calls` whose callers choose a postcondition that fits at `b`. -/
def callsAt (b : Ordinal.{0}) (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF) :
    CallSpec B GF Expr Val where
  spec W E e Q := iprop(⌜toVal e = none⌝ ∗ ∃ (E₀ : NSet Name) (Ψ : Val → iProp B GF),
    ⌜E₀ ⊆ E ∧ ∀ v, Fits b (Ψ v)⌝ ∗ (∀ v, Ψ v -∗ Q v) ∗
      (handoff tk interp (E₀, e, Ψ) ∨ stepPark β d tk interp W (E₀, e, Ψ)))
  mono _ _ hW _ _ _ := sep_mono_right <| exists_mono fun _ => exists_mono fun _ =>
    sep_mono_right <| sep_mono_right <| or_mono_right (stepPark_mono hW _)
  wand _ _ _ _ _ := by
    iintro ⟨⟨%he, %E₀, %Ψ, %hE, HΨ, H⟩, HQ⟩
    iframe %he
    iexists E₀, Ψ
    iframe %hE H
    iintro %v Hv
    iapply HQ
    iapply HΨ $$ Hv
  not_value _ _ _ _ := sep_elim_left
  mask_mono _ _ _ _ _ hE := sep_mono_right <| exists_mono fun _ => exists_mono fun _ =>
    sep_mono_left <| pure_mono fun h => ⟨subset_trans h.1 hE, h.2⟩

/-- So a program proved against `callsAt` is adequate by the theorem for `calls`. -/
theorem callsAt_le {b : Ordinal.{0}} :
    (callsAt b β d tk interp : CallSpec B GF Expr Val) ≤ calls β d tk interp :=
  fun _ _ _ _ => sep_mono_right <| exists_mono fun _ => exists_mono fun _ =>
    sep_mono_left <| pure_mono And.left

omit [InvIn GF U] [ProgramG B GF State Val] in
theorem fits_tokens {b : Ordinal.{0}} (htok : ∀ n φ, Fits b (tk.tok n φ)) (ns : List Nat)
    (φs : List K) : Fits b iprop([∗list] n;φ ∈ ns;φs, tk.tok n φ) := by
  induction ns generalizing φs with
  | nil =>
    cases φs with
    | nil => exact fits_emp b
    | cons => exact fits_false b
  | cons n ns ih =>
    cases φs with
    | nil => exact fits_false b
    | cons φ φs =>
      exact (htok n φ).sep (ih φs)

/-- `callsAt b` preserves fitting at `b`, if the tokens and the conditions of the contracts fit at
`b` and a contract is resumed only at a postcondition that fits at `b`. The families of claims at
the rank `b` against `callsAt b` can then be stored there (`Claims.AtRank.fits_known`). -/
theorem preservesFits_callsAt {b b' : Ordinal.{0}} [DecBelow d b'] (hb : b' ≤ b)
    (h0 : Rank.zero < b) (hP : ProgramRank B GF State Val b)
    (htok : ∀ n φ, Fits b (tk.tok n φ)) (hfit : ∀ φ x, Fits b (interp φ x))
    (hpost : ∀ φ x, interp φ x ⊢ ⌜PostFits b x⌝) :
    (callsAt b (.rank b') d tk interp : CallSpec B GF Expr Val).PreservesFits b where
  fits W hW E e Q hQ := by
    have hentry (φ : K) : Fits b (entry interp W φ) := Fits.forall fun x => by
      by_cases hx : PostFits b x
      · exact (hfit φ x).wand (hW x hx)
      · have h : iprop(interp φ x -∗ W x) = iprop(True) := BIBase.BiEntails.to_eq
          ⟨pure_intro trivial, wand_intro (sep_elim_right.trans
            ((hpost φ x).trans (pure_elim' fun h => absurd h hx)))⟩
        exact h ▸ fits_true b
    refine (fits_pure _ _).sep (Fits.exists fun E₀ => Fits.exists fun Ψ =>
      fits_pure_sep fun hΨ => (Fits.forall fun v => (hΨ.2 v).wand (hQ v)).sep (Fits.or ?_ ?_))
    · exact Fits.exists fun n => Fits.exists fun φ => (htok n φ).sep (hfit φ _)
    · exact Fits.forall fun σ => (hP.fits_stateInterp σ).wand (fits_fupd_of_le hb h0
        ((fits_pure _ _).sep (Fits.forall fun obs => Fits.forall fun e₂ =>
          Fits.forall fun σ₂ => Fits.forall fun efs => (fits_pure _ _).wand
            (fits_fupd_of_le hb h0 (Fits.exists fun φs =>
              (Fits.bigSepL fun _ φ => hentry φ).sep (Fits.forall fun ns =>
                (fits_tokens htok ns φs).wand (fits_fupd_of_le hb h0
                  ((hP.fits_stateInterp σ₂).sep ((hW (E₀, e₂, Ψ) hΨ.2).sep
                    (Fits.bigSepL fun _ ef => hW (⊤, ef, forkPost) hP.fits_forkPost))))))))))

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
