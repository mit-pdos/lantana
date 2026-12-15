module

public import NoStepIndex.ProgramLogic.Knowledge.Claims

/-! # Positions of a claim

The rules of a known claim by where it occurs: alone (positive), on the left of a wand (negative),
or on both sides of one (mixed), for any family of claims against any ambient call specification
`J`. They go through the plain weakest precondition of a claim at a knowledge (`Claims.plain`),
which runs no claim. A known claim gives it at what is known (`Claims.known_pwp`); the converse, a
bridge, fails in general (`Examples/ProgramLogic/Formula/PlainNotKnown.lean`,
`PlainNotKnownTask.lean`), and no rule here assumes it. See `docs/two-foundations.md` §5,
"Positions and replacement". -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

namespace Claims

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} (A : Claims PROP Nm K Expr Val C)

/-! ## Plain weakest preconditions -/

variable {A} {S : NSet Nm} {J : CallSpec PROP Nm Expr Val} {G : C → PROP} {c : C}

/-- A plain weakest precondition is valid: one step against `J` is taken before the licence is used,
the guard. -/
theorem valid_of_plain : A.plain S J G c ⊢ A.valid S J G c :=
  pwp_unfold.1.trans (wpStep_monotone (fun _ => gwp_mono_iface CallSpec.le_union_right) _)

/-- Introduction: a claim whose plain weakest precondition holds at every global knowledge is known.
-/
theorem known_of_plain {P : PROP} (h : ∀ G, A.Global S J G → P ⊢ A.plain S J G c) :
    P ⊢ A.known S J c :=
  known_intro fun G hG => (h G hG).trans valid_of_plain

variable (A) in
/-- Introduction from a smaller world: a weakest precondition of the expression of `c` over
`(S₀, d)` gives the known claim if every global world extends `(S₀, d)` (`hw`), at a smaller mask
(`hE`) and a stronger postcondition (`hq`). A claim proved in a lower world is known in this one. -/
theorem known_of_subWorld {S₀ E : NSet Nm} {d : K → PROP} {Φ : Val → PROP}
    (hw : ∀ G, A.Global S J G → SubWorld S₀ d S (A.dec G))
    (hE : NSet.Subset E (A.mask c))
    (hq : ∀ G, A.Global S J G → ∀ v, Φ v ⊢ A.post G c v) :
    pwp S₀ d J ⊥ E (A.expr c) Φ ⊢ A.known S J c :=
  known_intro fun G hG => pwp_unfold.1.trans <| A.valid_of_subWorld (hw G hG)
    CallSpec.le_union_right CallSpec.le_union_right hE (hq G hG)

/-- The plain weakest precondition at what is known is the known claim if every global world extends
the world at what is known (`hw`) and the postcondition at what is known entails the one at every
global knowledge (`hq`). -/
theorem stable_call
    (hw : ∀ G, A.Global S J G → SubWorld S (A.dec (A.known S J)) S (A.dec G))
    (hq : ∀ G, A.Global S J G → ∀ v, A.post (A.known S J) c v ⊢ A.post G c v) :
    A.plain S J (A.known S J) c ⊣⊢ A.known S J c :=
  ⟨known_of_plain fun G hG => (pwp_mono (hq G hG)).trans
      (pwp_weaken (hw G hG) (CallSpec.le_refl _) (NSet.Subset.refl _)),
    known_pwp⟩

/-! ## A claim in a negative position -/

theorem negative_elim (P : PROP) {D : PROP} (h : D ⊢ A.known S J c) :
    (A.known S J c -∗ P) ⊢ (D -∗ P) :=
  wand_mono_left h

/-! ## A claim in a mixed position -/

/-- Introduction in a mixed position: `F ⊢ K a -∗ K b` if at every global knowledge `G`, `F` with
`G a` gives the validity of `b` at `G`. No plain weakest precondition of `b` is needed. -/
theorem mixed_intro {a b : C} {F : PROP}
    (h : ∀ G, A.Global S J G → F ∗ G a ⊢ A.valid S J G b) :
    F ⊢ A.known S J a -∗ A.known S J b :=
  wand_intro <| known_intro fun G hG => (sep_mono_right (hG.known_le a)).trans (h G hG)

theorem mixed_elim {a b : C} {D : PROP} (h : D ⊢ A.known S J a) :
    (A.known S J a -∗ A.known S J b) ⊢ (D -∗ A.plain S J (A.known S J) b) :=
  (wand_mono_left h).trans (wand_mono_right known_pwp)

end Claims

end NoStepIndex

end
