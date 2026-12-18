module

public import NoStepIndex.ProgramLogic.WeakestPre.Fits
public import NoStepIndex.ProgramLogic.Knowledge.Claims
public import NoStepIndex.ProgramLogic.Knowledge.TotalClaims
public import NoStepIndex.Model.Combined.KnownFits

/-! # Claims at a rank of the tower

What is known of a family of claims under the bound `.rank b` fits at `b`, so that it can be
stored there. The model contributes storage: for a validity that fits at a rank `b` at the
knowledges that fit at `b`, what is known fits at `b` (`fits_known`,
`Model/Combined/KnownFits.lean`), and a proposition that fits at `Rank.succ r` can be the meaning of
a label of rank `r`. A family of claims is at the rank `b` (`Claims.AtRank`) when, at every
knowledge that fits at `b`, its decoder fits below `b` (`DecBelow`) and the preconditions, the
postconditions and the program parameters fit at `b`. A mask has no rank: the enabled tokens are
kept at the rank zero, so a masked update fits at every `b` above it, at every mask. Then validity
under the bound `.rank b`, against an ambient call specification that preserves fitting at `b`,
fits at `b` (`Claims.AtRank.fits_valid`, from `fits_wpStep` and `fits_pwp`,
`ProgramLogic/WeakestPre/Fits.lean`), and so does what is known. A weakest precondition under the
bound `.rank (Rank.succ r)` opens the invariants of rank `r`, so the claims of
`A.known (.rank (Rank.succ r)) J` are stored at the rank that they open
(`Claims.AtRank.fits_known`; for total correctness, `Claims.AtRank.fits_tknown`). See
`docs/consistent-knowledge.md` §2.3. -/

@[expose] public section

namespace NoStepIndex
open Iris
open Iris.ProgramLogic
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {C : Type _} {b : Ordinal.{0}}
variable {A : Claims B GF U Expr Val C} {J : CallSpec B GF Expr Val} {G : C → iProp B GF}

namespace Claims

/-! ## Claims at a rank -/

/-- The family of claims `A` is at the rank `b`: the program parameters fit at `b`, and at every
knowledge that fits at `b`, the decoder fits below `b` and the preconditions and the postconditions
fit at `b`. -/
structure AtRank (A : Claims B GF U Expr Val C) (b : Ordinal.{0}) : Prop
    extends ProgramRank B GF State Val b where
  /-- The decoder of a knowledge that fits fits below `b`: the meaning of every label of a rank
  below `b` fits at `b`. -/
  decBelow : ∀ G, FitsAll b G → DecBelow (A.dec G) b
  /-- The preconditions at a knowledge that fits fit. -/
  fits_pre : ∀ G, FitsAll b G → ∀ c, Fits b (A.pre G c)
  /-- The postconditions at a knowledge that fits fit. -/
  fits_post : ∀ G, FitsAll b G → ∀ c v, Fits b (A.post G c v)

/-- Validity at a knowledge that fits at `b`, under the bound `.rank b` above the rank zero, against
a call specification that preserves fitting at `b`, fits at `b`: the licence preserves fitting,
and so does its union with `J`. -/
theorem AtRank.fits_valid [h : RankLe (Rank.succ Rank.zero) b] [J.PreservesFits b]
    (hA : A.AtRank b) (hG : FitsAll b G) : FitsAll b (A.valid (.rank b) J G) := fun c => by
  haveI := hA.decBelow G hG
  have hbb : b ≤ b := Std.le_refl b
  have hb := Rank.succ_le_iff.1 h.le
  have hrun : (A.licence G).PreservesFits b := ⟨fun W _ E e Q hQ => by
    rw [licence_spec]
    exact Fits.exists fun c => (hG c).sep ((fits_pure _ _).sep ((hA.fits_pre G hG c).sep
      (Fits.forall fun v => (hA.fits_post G hG c v).wand (hQ v))))⟩
  exact (hA.fits_pre G hG c).wand <| fits_wpStep hbb hb hA.toProgramRank ‹_› _
    (fun _ ha => fits_pwp hbb hb hA.toProgramRank (CallSpec.PreservesFits.union (hJ := hrun)) ha)
    _ (hA.fits_post G hG c)

theorem AtRank.fits_generated [RankLe (Rank.succ Rank.zero) b] [J.PreservesFits b]
    (hA : A.AtRank b) (hG : A.Generated (.rank b) J G) : FitsAll b G :=
  NoStepIndex.fits_generated (fun _ h => hA.fits_valid h) hG

/-- What is known of claims at the rank `b`, under the bound `.rank b`, fits at `b`. -/
theorem AtRank.fits_known [RankLe (Rank.succ Rank.zero) b] [J.PreservesFits b]
    (hA : A.AtRank b) : FitsAll b (A.known (.rank b) J) :=
  hA.fits_generated generated_known

end Claims

/-! ## Total correctness -/

namespace Claims

variable {lt : C → C → Prop}

theorem AtRank.fits_tvalid [h : RankLe (Rank.succ Rank.zero) b] (hA : A.AtRank b)
    (hG : FitsAll b G) : FitsAll b (A.tvalid lt (.rank b) G) := fun c =>
  haveI := hA.decBelow G hG
  fits_pureImp fun _ => (hA.fits_pre G hG c).wand <| fits_twp (Std.le_refl b)
    (Rank.succ_le_iff.1 h.le) hA.toProgramRank (hA.fits_post G hG c)

theorem AtRank.fits_tgenerated [RankLe (Rank.succ Rank.zero) b] (hA : A.AtRank b)
    (hG : A.TGenerated lt (.rank b) G) : FitsAll b G :=
  NoStepIndex.fits_generated (fun _ h => hA.fits_tvalid h) hG

/-- What is known of total correctness of claims at the rank `b`, under the bound `.rank b`, fits
at `b`. -/
theorem AtRank.fits_tknown [RankLe (Rank.succ Rank.zero) b] (hA : A.AtRank b) :
    FitsAll b (A.tknown lt (.rank b)) :=
  hA.fits_tgenerated Lattice.generated_known

end Claims

end NoStepIndex

end
