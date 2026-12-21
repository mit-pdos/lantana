/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.Fits
public import Lantana.ProgramLogic.Knowledge.Claims
public import NoStepIndex.Model.Combined.KnownFits

/-! # Claims at a rank of the tower

What is known of a family of claims under the bound `.rank b` fits at `b`. When `b` is
`Rank.succ r`, it is then stored at `r` by a decoder that reads the labels of rank `r`; fitting at
a limit `b` stores nothing by itself. A family is at the rank `b` (`LClaims.AtRank`) when the
program parameters fit at `b` and, at every knowledge that fits at `b`, its decoder fits below
`b` and its preconditions and postconditions fit at `b`, at every thread. Then validity under
`.rank b`, against an ambient call specification that preserves fitting at `b`, fits at `b`
(`LClaims.AtRank.fits_valid`), and so does what is known (`LClaims.AtRank.fits_known`). A weakest
precondition under `.rank (Rank.succ r)` opens the invariants of rank `r`, so a claim is stored
at the rank that it opens. See
`docs/consistent-knowledge.md` §2.3.

## Main statements
`LClaims.AtRank`, `LClaims.AtRank.fits_valid`, `LClaims.AtRank.fits_known` -/

@[expose] public section

namespace Lantana
open Iris NoStepIndex
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3}
variable {Expr Val : Type} {C : Type _} {b : Ordinal.{2}}

namespace LClaims

/-! ## Claims at a rank -/

/-- The family of claims `A` is at the rank `b`: the program parameters fit at `b`, and at every
knowledge that fits at `b` the decoder fits below `b` and the pre- and postconditions fit at `b`,
at every thread. -/
structure AtRank {State Event : Type} [Language Expr State Event Val]
    [LProgramG B GF Expr State Event Val] (A : LClaims B GF U Expr Val C) (b : Ordinal.{2}) :
    Prop extends LProgramRank B GF Expr State Event Val b where
  /-- The decoder at a knowledge that fits fits below `b`. -/
  decBelow : ∀ G, FitsAll b G → DecBelow (A.dec G) b
  /-- The preconditions at a knowledge that fits fit. -/
  fits_pre : ∀ G, FitsAll b G → ∀ c i, Fits b (A.pre G c i)
  /-- The postconditions at a knowledge that fits fit. -/
  fits_post : ∀ G, FitsAll b G → ∀ c i v, Fits b (A.post G c i v)

variable [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {State Event Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
  [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {A : LClaims B GF U Expr Val C} {J : LCallSpec B GF Expr Val} {G : C → iProp B GF}

omit [InvIn GF U] [TraceIn Expr State Event B] [Crash Expr State Event Val] in
/-- The licence of a knowledge that fits at `b`, of a family of claims at the rank `b`, preserves
fitting at `b`. -/
theorem AtRank.licence_preservesFits (hA : A.AtRank b) (hG : FitsAll b G) :
    (A.licence G).PreservesFits b :=
  ⟨fun W _ i E e Q hQ => by
    rw [licence_spec]
    exact Fits.exists fun c => (hG c).sep ((fits_pure _ _).sep ((hA.fits_pre G hG c i).sep
      (Fits.forall fun v => (hA.fits_post G hG c i v).wand (hQ v))))⟩

/-- Validity under `.rank b` at a knowledge that fits at `b` fits at `b`. -/
theorem AtRank.fits_valid [h : RankLe (Rank.succ Rank.zero) b] [J.PreservesFits b]
    (hA : A.AtRank b) (hG : FitsAll b G) : FitsAll b (A.valid (.rank b) J G) := fun c => by
  haveI := hA.decBelow G hG
  have hb := Rank.succ_le_iff.1 h.le
  have hrun : (A.licence G).PreservesFits b := hA.licence_preservesFits hG
  exact Fits.forall fun i => (hA.fits_pre G hG c i).wand <|
    fits_lwpStep hb hA.toLProgramRank ‹_› _
      (fun _ ha => fits_plwp hb hA.toLProgramRank (LCallSpec.PreservesFits.union (hJ := hrun)) ha)
      _ (hA.fits_post G hG c i)

/-- Every generated knowledge fits at `b`. -/
theorem AtRank.fits_generated [RankLe (Rank.succ Rank.zero) b] [J.PreservesFits b]
    (hA : A.AtRank b) (hG : A.Generated (.rank b) J G) : FitsAll b G :=
  NoStepIndex.fits_generated (fun _ h => hA.fits_valid h) hG

/-- What is known under `.rank b` fits at `b`. -/
theorem AtRank.fits_known [RankLe (Rank.succ Rank.zero) b] [J.PreservesFits b]
    (hA : A.AtRank b) : FitsAll b (A.known (.rank b) J) :=
  hA.fits_generated generated_known

end LClaims

end Lantana

end
