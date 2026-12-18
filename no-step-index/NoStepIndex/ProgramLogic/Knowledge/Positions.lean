module

public import NoStepIndex.ProgramLogic.Knowledge.Claims

/-! # Positions of a claim

The rules of a known claim by where it occurs: alone (positive), on the left of a wand (negative),
or on both sides of one (mixed), for any family of claims against any ambient call specification
`J`. They go through the plain weakest precondition of a claim at a knowledge (`Claims.plain`),
which runs no claim. A known claim gives it at what is known (`Claims.known_plain`); the converse, a
bridge, fails in general (`Examples/ProgramLogic/Formula/PlainNotKnown.lean`,
`PlainNotKnownTask.lean`), and no rule here assumes it. See `docs/two-foundations.md` §5,
"Positions and replacement". -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language

namespace Claims

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Ce Nm K : Type _}
  [Registry PROP Ce Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} (A : Claims PROP Nm K Expr Val C)

/-! ## Plain weakest preconditions -/

variable {A} {S : NSet Ce} {J : CallSpec PROP Nm Expr Val} {G : C → PROP} {c : C}

/-- A plain weakest precondition is valid: one step against `J` is taken before the licence is used,
the guard. -/
theorem valid_of_plain : A.plain S J G c ⊢ A.valid S J G c :=
  pwp_unfold.1.trans (wpStep_monotone (fun _ => gwp_mono_callSpec CallSpec.le_union_right) _)

/-- Introduction: a claim whose plain weakest precondition holds at every generated knowledge is
known. -/
theorem known_of_plain {P : PROP} (h : ∀ G, A.Generated S J G → P ⊢ A.plain S J G c) :
    P ⊢ A.known S J c :=
  known_intro fun G hG => (h G hG).trans valid_of_plain

variable (A) in
/-- Introduction over a smaller domain and decoder: a weakest precondition of the expression of `c`
over `(S₀, d)` gives the known claim if `(S, A.dec G)` extends `(S₀, d)` at every generated
knowledge `G` (`hw`), at a smaller mask (`hE`) and a stronger postcondition (`hpost`). A claim
proved over a lower library is known in this one. -/
theorem known_of_fupdLe {S₀ : NSet Ce} {E : NSet Nm} {d : K → PROP} {Φ : Val → PROP}
    (hw : ∀ G, A.Generated S J G → FUpdLe S₀ d S (A.dec G))
    (hE : E ⊆ A.mask c)
    (hpost : ∀ G, A.Generated S J G → ∀ v, Φ v ⊢ A.post G c v) :
    pwp S₀ d J ⊥ E (A.expr c) Φ ⊢ A.known S J c :=
  known_intro fun G hG => pwp_unfold.1.trans <| A.valid_of_fupdLe (hw G hG)
    CallSpec.le_union_right CallSpec.le_union_right hE (hpost G hG)

/-- The plain weakest precondition at what is known is the known claim if, at every generated
knowledge `G`, `(S, A.dec G)` extends `(S, A.dec (A.known S J))` (`hw`) and the postcondition at
what is known entails the one at `G` (`hpost`). -/
theorem plain_known_of_fupdLe
    (hw : ∀ G, A.Generated S J G → FUpdLe S (A.dec (A.known S J)) S (A.dec G))
    (hpost : ∀ G, A.Generated S J G → ∀ v, A.post (A.known S J) c v ⊢ A.post G c v) :
    A.plain S J (A.known S J) c ⊣⊢ A.known S J c :=
  ⟨known_of_plain fun G hG => (pwp_mono (hpost G hG)).trans
      (pwp_mono_fupdLe (hw G hG) (CallSpec.le_refl _) subset_refl),
    known_plain⟩

/-! ## A claim in a negative position -/

theorem negative_elim (P : PROP) {Q : PROP} (h : Q ⊢ A.known S J c) :
    (A.known S J c -∗ P) ⊢ (Q -∗ P) :=
  wand_mono_left h

/-! ## A claim in a mixed position -/

/-- Introduction in a mixed position: `P ⊢ A.known S J c -∗ A.known S J c'` if at every generated
knowledge `G`, `P` with `G c` gives the validity of `c'` at `G`. No plain weakest precondition of
`c'` is needed. -/
theorem mixed_intro {c c' : C} {P : PROP}
    (h : ∀ G, A.Generated S J G → P ∗ G c ⊢ A.valid S J G c') :
    P ⊢ A.known S J c -∗ A.known S J c' :=
  wand_intro <| known_intro fun G hG => (sep_mono_right (hG.known_le c)).trans (h G hG)

theorem mixed_elim {c c' : C} {Q : PROP} (h : Q ⊢ A.known S J c) :
    (A.known S J c -∗ A.known S J c') ⊢ (Q -∗ A.plain S J (A.known S J) c') :=
  (wand_mono_left h).trans (wand_mono_right known_plain)

end Claims

end NoStepIndex

end
