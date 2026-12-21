/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Knowledge.Claims

/-! # Positions of a claim

The rules of a known claim by where it occurs: alone (positive), on the left of a wand (negative),
or on both sides of one (mixed). They go through the plain weakest precondition (`LClaims.plain`),
which a known claim gives at what is known (`LClaims.known_plain`); the converse, a bridge, fails in
general, and no rule here assumes it. See `docs/two-foundations.md` §5, "Positions and
replacement".

## Main statements
`LClaims.valid_of_plain`, `LClaims.known_of_plain`, `LClaims.mixed_intro`,
`LClaims.mixed_elim` -/

@[expose] public section

namespace Lantana
open Iris BI NoStepIndex
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open Ordinals (Ordinal)

namespace LClaims

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {C : Type _} {A : LClaims B GF U Expr Val C}

/-! ## Plain weakest preconditions -/

variable {β : Bound Ordinal.{2}} {J : LCallSpec B GF Expr Val} {G : C → iProp B GF} {c : C}

/-- A plain weakest precondition, which runs no claim, gives validity. -/
theorem valid_of_plain : A.plain β J G c ⊢ A.valid β J G c :=
  forall_mono fun _ => wand_mono_right <| plwp_unfold.1.trans
    (lwpStep_monotone (fun _ => glwp_mono_callSpec LCallSpec.le_union_right) _)

/-- A claim whose plain weakest precondition holds at every generated knowledge is known. -/
theorem known_of_plain {P : iProp B GF}
    (h : ∀ G, A.Generated β J G → P ⊢ A.plain β J G c) :
    P ⊢ A.known β J c :=
  known_intro fun G hG => (h G hG).trans valid_of_plain

/-! ## A claim in a negative position -/

/-- A known claim on the left of a wand may be replaced by what gives it. -/
theorem negative_elim (P : iProp B GF) {Q : iProp B GF} (h : Q ⊢ A.known β J c) :
    (A.known β J c -∗ P) ⊢ (Q -∗ P) :=
  wand_mono_left h

/-! ## A claim in a mixed position -/

/-- A claim known from another: validity of `c'` at every generated knowledge, assuming the
claim `c` of that knowledge, with no plain weakest precondition of `c'`. -/
theorem mixed_intro {c c' : C} {P : iProp B GF}
    (h : ∀ G, A.Generated β J G → P ∗ G c ⊢ A.valid β J G c') :
    P ⊢ A.known β J c -∗ A.known β J c' :=
  wand_intro <| known_intro fun G hG => (sep_mono_right (hG.known_le c)).trans (h G hG)

/-- A claim known from another, used from what gives the other: its plain weakest
precondition. -/
theorem mixed_elim {c c' : C} {Q : iProp B GF} (h : Q ⊢ A.known β J c) :
    (A.known β J c -∗ A.known β J c') ⊢
      (Q -∗ A.plain β J (A.known β J) c') :=
  (wand_mono_left h).trans (wand_mono_right known_plain)

end LClaims

end Lantana

end
