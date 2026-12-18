module

public import NoStepIndex.ProgramLogic.Ranks.WeakestPre
public import NoStepIndex.ProgramLogic.Knowledge.Claims
public import NoStepIndex.ProgramLogic.Knowledge.TotalClaims
public import NoStepIndex.Model.Combined.KnownFits

/-! # Knowledge at a rank of the tower

How claims about programs meet the stratified model. The model contributes storage: for a validity
that fits at a rank `b` at the knowledges that fit at `b`, what is known fits at `b` (`fits_known`,
`Model/Combined/KnownFits.lean`), and a proposition that fits at `Rank.succ r` can be the meaning of
a label of rank `r`. A family of claims is at the rank `b` (`Claims.AtRank`) when its masks lie
below `b` and, at every knowledge that fits at `b`, world satisfaction over the names below `b`,
the postconditions and the program parameters fit at `b`. Then validity against an ambient call
specification that preserves fitting at `b` fits at `b`, and so does what is known. A weakest
precondition over the names below `Rank.succ r` opens the invariants of rank `r`, so the claims of
`A.known (below b) J` are stored at the rank that they open. The rules of the claims are those of
`ProgramLogic/Knowledge/Claims.lean` at the domain `below b`. See `docs/consistent-knowledge.md`
§2.3.

## Main statements

`Claims.AtRank.fits_valid`, `Claims.AtRank.fits_known`, `Claims.AtRank.fits_tknown` -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {C : Type _} {b : I}
variable {A : Claims (IProp I B GF) (IName I) (Label I B GF U) Expr Val C}
  {J : CallSpec (IProp I B GF) (IName I) Expr Val} {G : C → IProp I B GF}

namespace Claims

/-! ## Claims at a rank -/

/-- The family of claims `A` is at the rank `b`: its masks lie below `b`, and at every knowledge
that fits at `b`, world satisfaction over the names below `b`, the postconditions and the program
parameters fit at `b`. -/
structure AtRank (A : Claims (IProp I B GF) (IName I) (Label I B GF U) Expr Val C) (b : I) :
    Prop where
  /-- World satisfaction over the names below `b`, at the decoder of a knowledge that fits, fits. -/
  fits_wsat : ∀ G, FitsAll b G → Fits b (wsat (below b) (A.dec G))
  /-- The masks of the claims lie below `b`. -/
  mask_subset : ∀ c, NSet.Subset (A.mask c) (below b)
  /-- The postconditions at a knowledge that fits fit. -/
  fits_post : ∀ G, FitsAll b G → ∀ c v, Fits b (A.post G c v)
  /-- The state interpretation fits. -/
  fits_stateInterp : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ)
  /-- The postcondition of forked threads fits. -/
  fits_forkPost : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v)

/-- Validity at a knowledge that fits at `b`, over the names below `b`, against a call specification
that preserves fitting at `b`, fits at `b`: the licence preserves fitting, and so does its union
with `J`. -/
theorem AtRank.fits_valid [J.PreservesFits b] (hA : A.AtRank b) (hG : FitsAll b G) :
    FitsAll b (A.valid (below b) J G) := fun c => by
  have hw := hA.fits_wsat G hG
  have hrun : (A.licence G).PreservesFits b := ⟨fun W _ E e Q hQ => by
    rw [licence_spec]
    exact Fits.exists fun c => (hG c).sep ((fits_pure _ _).sep
      (Fits.forall fun v => (hA.fits_post G hG c v).wand (hQ.2 v)))⟩
  have hP : ProgramRank I B GF State Val b := ⟨hA.fits_stateInterp, hA.fits_forkPost⟩
  exact fits_wpStep hw (NSet.Subset.refl _) hP ‹_› _
    (fun _ ha => fits_pwp hw (NSet.Subset.refl _) hP (CallSpec.PreservesFits.union (hJ := hrun)) ha)
    _ ⟨hA.mask_subset c, hA.fits_post G hG c⟩

theorem AtRank.fits_generated [J.PreservesFits b] (hA : A.AtRank b)
    (hG : A.Generated (below b) J G) : FitsAll b G :=
  NoStepIndex.fits_generated (fun _ h => hA.fits_valid h) hG

/-- What is known of claims at the rank `b`, over the names below `b`, fits at `b`. -/
theorem AtRank.fits_known [J.PreservesFits b] (hA : A.AtRank b) :
    FitsAll b (A.known (below b) J) :=
  hA.fits_generated generated_known

end Claims

/-! ## Total correctness -/

/-- A proposition under a hypothesis of the meta-logic (`Lattice.pureImp`) fits if it fits when the
hypothesis holds. -/
theorem fits_pureImp {φ : Prop} {P : IProp I B GF} (h : φ → Fits b P) :
    Fits b (Lattice.pureImp φ P) :=
  Fits.sForall fun _ hp => hp.2 ▸ h hp.1

namespace Claims

variable {lt : C → C → Prop}

theorem AtRank.fits_tvalid (hA : A.AtRank b) (hG : FitsAll b G) :
    FitsAll b (A.tvalid lt (below b) G) := fun c =>
  fits_pureImp fun _ => fits_twp (hA.fits_wsat G hG) (NSet.Subset.refl _)
    ⟨hA.fits_stateInterp, hA.fits_forkPost⟩ ⟨hA.mask_subset c, hA.fits_post G hG c⟩

theorem AtRank.fits_tgenerated (hA : A.AtRank b) (hG : A.TGenerated lt (below b) G) :
    FitsAll b G :=
  NoStepIndex.fits_generated (fun _ h => hA.fits_tvalid h) hG

/-- What is known of total correctness of claims at the rank `b` fits at `b`. -/
theorem AtRank.fits_tknown (hA : A.AtRank b) : FitsAll b (A.tknown lt (below b)) :=
  hA.fits_tgenerated Lattice.generated_known

end Claims

end NoStepIndex

end
