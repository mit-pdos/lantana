module

public import NoStepIndex.ProgramLogic.Ranks.WeakestPre
public import NoStepIndex.ProgramLogic.Knowledge.Claims
public import NoStepIndex.ProgramLogic.Knowledge.ClaimsTotal
public import NoStepIndex.Model.Combined.Support

/-! # Knowledge at a level of the tower

How claims about code meet the stratified model. The model contributes storage: for a validity that
fits at a rank `b` at the knowledges that fit at `b`, what is known fits at `b` (`fits_known`,
`Model/Combined/Support.lean`), and a proposition that fits at `Rank.succ r` can be the meaning of a
label of rank `r`. A family of claims is at the level `b` (`Claims.AtLevel`) when its masks lie
below `b` and, at every knowledge that fits at `b`, world satisfaction over the names below `b`,
the postconditions and the program parameters fit at `b`. Then validity against an ambient call
specification that preserves fitting at `b` fits at `b`, and so does what is known. A weakest
precondition over the names below `Rank.succ r` opens the invariants of rank `r`, so the claims of
`A.known (below b) J` are stored at the rank that they open. The rules of the claims are those of
`ProgramLogic/Knowledge/Claims.lean` at the domain `below b`. See `docs/consistent-knowledge.md`
§2.3.

## Main statements

`Claims.AtLevel.fits_valid`, `Claims.AtLevel.fits_known`, `Claims.AtLevel.fits_tknown` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {C : Type _} {b : I}

namespace Claims

/-! ## Claims at a level -/

/-- The family of claims `A` is at the level `b`: its masks lie below `b`, and at every knowledge
that fits at `b`, world satisfaction over the names below `b`, the postconditions and the program
parameters fit at `b`. -/
structure AtLevel (A : Claims (IProp I B GF) (IName I) (Label I B GF U) Expr Val C) (b : I) :
    Prop where
  /-- World satisfaction over the names below `b`, at the decoder of a knowledge that fits, fits. -/
  wsat : ∀ G, FitsAll b G → Fits b (wsat (below b) (A.dec G))
  /-- The masks of the claims lie below `b`. -/
  mask : ∀ c, NSet.Subset (A.mask c) (below b)
  /-- The postconditions at a knowledge that fits fit. -/
  post : ∀ G, FitsAll b G → ∀ c v, Fits b (A.post G c v)
  /-- The state interpretation fits. -/
  state : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ)
  /-- The postcondition of forked threads fits. -/
  fork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v)

variable {A : Claims (IProp I B GF) (IName I) (Label I B GF U) Expr Val C}
  {J : CallSpec (IProp I B GF) (IName I) Expr Val} {G : C → IProp I B GF}

/-- Validity at a knowledge that fits at `b`, over the names below `b`, against a call specification
that preserves fitting at `b`, fits at `b`: the licence preserves fitting, and so does its union
with `J`. -/
theorem AtLevel.fits_valid [J.FitsAt b] (hA : A.AtLevel b) (hG : FitsAll b G) :
    FitsAll b (A.valid (below b) J G) := fun c => by
  have hw := hA.wsat G hG
  have hrun : (A.runSpec G).FitsAt b := ⟨fun X _ E e Q hQ => by
    rw [runSpec_spec]
    exact Fits.exists fun c => (hG c).sep ((fits_pure _ _).sep
      (Fits.forall fun v => (hA.post G hG c v).wand (hQ.2 v)))⟩
  exact fits_wpStep hw (NSet.Subset.refl _) hA.state hA.fork ‹_› _
    (fun a ha => fits_pwp_of hw (NSet.Subset.refl _) hA.state hA.fork
      (CallSpec.FitsAt.union (hC := hrun)) ha.1 ha.2) _ ⟨hA.mask c, hA.post G hG c⟩

theorem AtLevel.fits_global [J.FitsAt b] (hA : A.AtLevel b)
    (hG : A.Global (below b) J G) : FitsAll b G :=
  fits_generated (fun _ h => hA.fits_valid h) hG

/-- What is known of claims at the level `b`, over the names below `b`, fits at `b`. -/
theorem AtLevel.fits_known [J.FitsAt b] (hA : A.AtLevel b) :
    FitsAll b (A.known (below b) J) :=
  hA.fits_global global_known

/-! ## Total correctness -/

/-- A proposition under a hypothesis of the meta-logic (`Lattice.guard`) fits if it fits when the
hypothesis holds. -/
theorem fits_guard {φ : Prop} {P : IProp I B GF} (h : φ → Fits b P) :
    Fits b (Lattice.guard φ P) :=
  Fits.sForall fun _ hp => hp.2 ▸ h hp.1

variable {lt : C → C → Prop}

theorem AtLevel.fits_tvalid (hA : A.AtLevel b) (hG : FitsAll b G) :
    FitsAll b (A.tvalid lt (below b) G) := fun c =>
  fits_guard fun _ => fits_twp_of (hA.wsat G hG) (NSet.Subset.refl _) hA.state hA.fork
    (hA.mask c) (hA.post G hG c)

theorem AtLevel.fits_tglobal (hA : A.AtLevel b) (hG : A.TGlobal lt (below b) G) :
    FitsAll b G :=
  fits_generated (fun _ h => hA.fits_tvalid h) hG

/-- What is known of total correctness of claims at the level `b` fits at `b`. -/
theorem AtLevel.fits_tknown (hA : A.AtLevel b) : FitsAll b (A.tknown lt (below b)) :=
  hA.fits_tglobal Lattice.generated_known

end Claims

end NoStepIndex

end
