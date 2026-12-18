module

public import NoStepIndex.ProgramLogic.Ranks.WeakestPre
public import NoStepIndex.ProgramLogic.Knowledge.Claims
public import NoStepIndex.ProgramLogic.Knowledge.TotalClaims
public import NoStepIndex.Model.Combined.KnownFits

/-! # Knowledge at a rank of the tower

How claims about programs meet the stratified model. The model contributes storage: for a validity
that fits at a rank `b` at the knowledges that fit at `b`, what is known fits at `b` (`fits_known`,
`Model/Combined/KnownFits.lean`), and a proposition that fits at `Rank.succ r` can be the meaning of
a label of rank `r`. A family of claims is at the rank `b` (`Claims.AtRank`) when, at every
knowledge that fits at `b`, world satisfaction over the cells of rank below `b`, the postconditions
and the program parameters fit at `b`. A mask has no rank: the enabled tokens are kept at the rank
zero, so a masked update fits at every `b` above it, at every mask. Then, under the bound
`.rank b`, validity against an ambient call specification that preserves fitting at `b` fits at
`b`, and so does what is known. A weakest precondition under the bound `.rank (Rank.succ r)` opens
the invariants of rank `r`, so the claims of `A.known (below (.rank b)) J` are stored at the rank
that they open (`Claims.AtRank.fits_known`; for total correctness, `Claims.AtRank.fits_tknown`).
The rules of the claims are those of `ProgramLogic/Knowledge/Claims.lean` at the domain
`below (.rank b)`. A directory of its own because the layer check gives each directory one
foundation (`scripts/check-layers.py`, R6), and this file needs both. See
`docs/consistent-knowledge.md` §2.3. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA Registry Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {C : Type _} {b : I}
variable {A : Claims (IProp I B GF) Name (Label I B GF U) Expr Val C}
  {J : CallSpec (IProp I B GF) Name Expr Val} {G : C → IProp I B GF}

namespace Claims

/-! ## Claims at a rank -/

/-- The family of claims `A` is at the rank `b`: the program parameters fit at `b`, and at every
knowledge that fits at `b`, world satisfaction over the cells of rank below `b` and the
postconditions fit at `b`. -/
structure AtRank (A : Claims (IProp I B GF) Name (Label I B GF U) Expr Val C) (b : I) : Prop
    extends ProgramRank I B GF State Val b where
  /-- World satisfaction over the cells of rank below `b`, at the decoder of a knowledge that fits,
  fits. -/
  fits_wsat : ∀ G, FitsAll b G → Fits b (wsat (below (.rank b)) (A.dec G))
  /-- The postconditions at a knowledge that fits fit. -/
  fits_post : ∀ G, FitsAll b G → ∀ c v, Fits b (A.post G c v)

/-- Validity at a knowledge that fits at `b`, under the bound `.rank b` above the rank zero, against
a call specification that preserves fitting at `b`, fits at `b`: the licence preserves fitting,
and so does its union with `J`. -/
theorem AtRank.fits_valid [h : RankLe (Rank.succ Rank.zero) b] [J.PreservesFits b]
    (hA : A.AtRank b) (hG : FitsAll b G) : FitsAll b (A.valid (below (.rank b)) J G) := fun c => by
  have hw := hA.fits_wsat G hG
  have hb := Rank.succ_le_iff.1 h.le
  have hrun : (A.licence G).PreservesFits b := ⟨fun W _ E e Q hQ => by
    rw [licence_spec]
    exact Fits.exists fun c => (hG c).sep ((fits_pure _ _).sep
      (Fits.forall fun v => (hA.fits_post G hG c v).wand (hQ v)))⟩
  exact fits_wpStep hw hb hA.toProgramRank ‹_› _
    (fun _ ha => fits_pwp hw hb hA.toProgramRank (CallSpec.PreservesFits.union (hJ := hrun)) ha)
    _ (hA.fits_post G hG c)

theorem AtRank.fits_generated [RankLe (Rank.succ Rank.zero) b] [J.PreservesFits b]
    (hA : A.AtRank b) (hG : A.Generated (below (.rank b)) J G) : FitsAll b G :=
  NoStepIndex.fits_generated (fun _ h => hA.fits_valid h) hG

/-- What is known of claims at the rank `b`, under the bound `.rank b`, fits at `b`. -/
theorem AtRank.fits_known [RankLe (Rank.succ Rank.zero) b] [J.PreservesFits b]
    (hA : A.AtRank b) : FitsAll b (A.known (below (.rank b)) J) :=
  hA.fits_generated generated_known

end Claims

/-! ## Total correctness -/

namespace Claims

variable {lt : C → C → Prop}

theorem AtRank.fits_tvalid [h : RankLe (Rank.succ Rank.zero) b] (hA : A.AtRank b)
    (hG : FitsAll b G) : FitsAll b (A.tvalid lt (below (.rank b)) G) := fun c =>
  fits_pureImp fun _ => fits_twp (hA.fits_wsat G hG) (Rank.succ_le_iff.1 h.le)
    hA.toProgramRank (hA.fits_post G hG c)

theorem AtRank.fits_tgenerated [RankLe (Rank.succ Rank.zero) b] (hA : A.AtRank b)
    (hG : A.TGenerated lt (below (.rank b)) G) : FitsAll b G :=
  NoStepIndex.fits_generated (fun _ h => hA.fits_tvalid h) hG

/-- What is known of total correctness of claims at the rank `b`, under the bound `.rank b`, fits
at `b`. -/
theorem AtRank.fits_tknown [RankLe (Rank.succ Rank.zero) b] (hA : A.AtRank b) :
    FitsAll b (A.tknown lt (below (.rank b))) :=
  hA.fits_tgenerated Lattice.generated_known

end Claims

end NoStepIndex

end
