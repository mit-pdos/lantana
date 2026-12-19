module

public import NoStepIndex.ProgramLogic.Knowledge.Claims

/-! # Positions of a claim

The rules of a known claim by where it occurs: alone (positive), on the left of a wand (negative),
or on both sides of one (mixed). They go through the plain weakest precondition (`Claims.plain`),
which a known claim gives at what is known (`Claims.known_plain`); the converse, a bridge, fails in
general, and no rule here assumes it. See `docs/two-foundations.md` §5, "Positions and
replacement". -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.Std.LawfulSet
open Iris.ProgramLogic
open Ordinals (Ordinal)

namespace Claims

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {C : Type _} (A : Claims B GF U Expr Val C)

/-! ## Plain weakest preconditions -/

variable {A} {β : Bound Ordinal.{0}} {J : CallSpec B GF Expr Val} {G : C → iProp B GF} {c : C}

theorem valid_of_plain : A.plain β J G c ⊢ A.valid β J G c :=
  wand_mono_right <|
    pwp_unfold.1.trans (wpStep_monotone (fun _ => gwp_mono_callSpec CallSpec.le_union_right) _)

theorem known_of_plain {P : iProp B GF} (h : ∀ G, A.Generated β J G → P ⊢ A.plain β J G c) :
    P ⊢ A.known β J c :=
  known_intro fun G hG => (h G hG).trans valid_of_plain

variable (A) in
/-- Introduction from another bound and decoder: a claim proved over a lower library is known in
this one. -/
theorem known_of_fupdLe {β₀ : Bound Ordinal.{0}} {E : NSet Name}
    {d : Label Ordinal.{0} B GF U → iProp B GF}
    {P : iProp B GF} {Φ : Val → iProp B GF}
    (hw : ∀ G, A.Generated β J G → FUpdLe β₀ d β (A.dec G))
    (hE : E ⊆ A.mask c) (hpre : ∀ G, A.Generated β J G → A.pre G c ⊢ P)
    (hpost : ∀ G, A.Generated β J G → ∀ v, Φ v ⊢ A.post G c v) :
    (P -∗ pwp β₀ d J ⊥ E (A.expr c) Φ) ⊢ A.known β J c :=
  known_intro fun G hG => (wand_mono (hpre G hG) pwp_unfold.1).trans <|
    A.valid_of_fupdLe (hw G hG) CallSpec.le_union_right CallSpec.le_union_right hE (hpost G hG)

theorem plain_known_of_fupdLe
    (hw : ∀ G, A.Generated β J G → FUpdLe β (A.dec (A.known β J)) β (A.dec G))
    (hpre : ∀ G, A.Generated β J G → A.pre G c ⊢ A.pre (A.known β J) c)
    (hpost : ∀ G, A.Generated β J G → ∀ v, A.post (A.known β J) c v ⊢ A.post G c v) :
    A.plain β J (A.known β J) c ⊣⊢ A.known β J c :=
  ⟨known_of_plain fun G hG => wand_mono (hpre G hG) <| (pwp_mono (hpost G hG)).trans
      (pwp_mono_fupdLe (hw G hG) (CallSpec.le_refl _) subset_refl),
    known_plain⟩

/-! ## A claim in a negative position -/

theorem negative_elim (P : iProp B GF) {Q : iProp B GF} (h : Q ⊢ A.known β J c) :
    (A.known β J c -∗ P) ⊢ (Q -∗ P) :=
  wand_mono_left h

/-! ## A claim in a mixed position -/

/-- No plain weakest precondition of `c'` is needed. -/
theorem mixed_intro {c c' : C} {P : iProp B GF}
    (h : ∀ G, A.Generated β J G → P ∗ G c ⊢ A.valid β J G c') :
    P ⊢ A.known β J c -∗ A.known β J c' :=
  wand_intro <| known_intro fun G hG => (sep_mono_right (hG.known_le c)).trans (h G hG)

theorem mixed_elim {c c' : C} {Q : iProp B GF} (h : Q ⊢ A.known β J c) :
    (A.known β J c -∗ A.known β J c') ⊢ (Q -∗ A.plain β J (A.known β J) c') :=
  (wand_mono_left h).trans (wand_mono_right known_plain)

end Claims

end NoStepIndex

end
