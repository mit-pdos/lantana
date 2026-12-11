import NoStepIndex.Core.Tower.WeakestPre
import NoStepIndex.Lib.Knowledge.Claims
import NoStepIndex.Lib.Knowledge.ClaimsTotal

/-! # Knowledge at a level of the tower

How consistent knowledge (`docs/consistent-knowledge.md`) meets the stratified model. The model
contributes one fact. The knowledges that fit at a rank `b` (`FitsAll b`) are closed under the
meets of the lattice of families (`FitsAll.sInf`); so, for a validity `V` that fits at `b` at
the knowledges that fit at `b`, every global knowledge fits at `b` (`fits_generated`: induction
on the generation), and what is known is one of them (`fits_known`). A proposition that fits at
`b = Rank.succ r` is the body of an application label of rank `r` (`Stratified`,
`NoStepIndex/Core/Tower/Decoder.lean`): what is known at a level is stored one rank below it.

The tower orders the levels and each level closes its own knowledge; a level uses the knowledge
of the levels below it as it is, with no quantification (`Lattice.knownStrat`).

For claims about code (`Claims`, `NoStepIndex/Lib/Knowledge/Claims.lean`): a family of claims is *at
the level `b`* (`Claims.AtLevel`) when, at every knowledge that fits at `b`, world satisfaction
over the cut at `b` at the decoder of that knowledge fits at `b`, and so do the postconditions;
the masks lie below `b` and the program parameters fit at `b`. Then

* the validity of a claim at a knowledge that fits, over the cut at `b` and against an ambient
  interface that preserves fitting, fits at `b` (`Claims.AtLevel.fits_valid`): it is a step into
  a weakest precondition over the cut at `b`;
* so every global knowledge over the cut at `b` fits at `b` (`Claims.AtLevel.fits_global`), and
  so does what is known (`Claims.AtLevel.fits_known`).

The rules of the claims are those of `NoStepIndex/Lib/Knowledge/Claims.lean` at the domain `cut b`;
nothing is restated here. A weakest precondition over the cut at `Rank.succ r` opens the
invariants of rank `r`. So an invariant of rank `r` holds claims whose weakest preconditions
open the invariants of rank `r`, that invariant included: the claims of `A.known (cut b) J` are
stored at the rank that they open.

The same holds of the claims of total correctness (`NoStepIndex/Lib/Knowledge/ClaimsTotal.lean`):
`Claims.AtLevel.fits_tvalid`, `Claims.AtLevel.fits_tglobal`, `Claims.AtLevel.fits_tknown`. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}
variable {C : Type _} {b : I}

/-! ## The knowledges that fit -/

/-- The knowledge `G` fits at `b`. -/
def FitsAll (b : I) (G : C → IProp I B U) : Prop := ∀ c, Fits b (G c)

/-- The knowledges that fit at `b` are closed under the meets of the lattice of families. -/
theorem FitsAll.sInf {s : (C → IProp I B U) → Prop} (h : ∀ X, s X → FitsAll b X) :
    FitsAll b (Lattice.sInf s) := fun c =>
  fits_sInf_apply (G := fun _ => True) (fun X hX c _ => h X hX c) c trivial

variable {V : (C → IProp I B U) → C → IProp I B U}

/-- **A global knowledge of a level fits at it.** For a validity that fits at `b` at the
knowledges that fit at `b`, every knowledge that it generates fits at `b`. -/
theorem fits_generated (hV : ∀ G, FitsAll b G → FitsAll b (V G)) {G : C → IProp I B U}
    (h : Generated V G) : FitsAll b G :=
  generated_mem (fun _ h => FitsAll.sInf h) hV h

/-- **What is known at a level fits at it.** -/
theorem fits_known (hV : ∀ G, FitsAll b G → FitsAll b (V G)) : FitsAll b (known V) :=
  fits_generated hV generated_known

/-- A proposition under a hypothesis of the meta-logic (`Lattice.guard`) fits if it fits when the
hypothesis holds. -/
theorem fits_guard {φ : Prop} {P : IProp I B U} (h : φ → Fits b P) :
    Fits b (Lattice.guard φ P) :=
  Fits.sForall fun _ hp => hp.2 ▸ h hp.1

end

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]
variable {C : Type _} {b : I}

/-! ## Claims at a level -/

/-- The family of claims `A` is at the level `b`: at every knowledge that fits at `b`, world
satisfaction over the cut at `b` and the postconditions fit at `b`; the masks lie below `b`; the
program parameters fit at `b`. -/
structure Claims.AtLevel (A : Claims (IProp I B U) (IName I) (Label I B U) Expr Val C) (b : I) :
    Prop where
  /-- World satisfaction over the cut, at the decoder of a knowledge that fits, fits. -/
  wsat : ∀ G, FitsAll b G → Fits b (wsat (cut b) (A.dec G))
  /-- The masks of the claims lie below `b`. -/
  mask : ∀ c, NSet.Subset (A.mask c) (cut b)
  /-- The postconditions at a knowledge that fits fit. -/
  post : ∀ G, FitsAll b G → ∀ c v, Fits b (A.post G c v)
  /-- The state interpretation fits. -/
  state : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ)
  /-- The postcondition of forked threads fits. -/
  fork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v)

variable {A : Claims (IProp I B U) (IName I) (Label I B U) Expr Val C}
  {J : Iface (IProp I B U) (IName I) Expr Val} {G : C → IProp I B U}

/-- The validity of a claim at a knowledge that fits at `b`, over the cut at `b` and against an
ambient interface that preserves fitting at `b`, fits at `b`. -/
theorem Claims.AtLevel.fits_valid [hJ : J.FitsAt (State := State) (Obs := Obs) b]
    (hA : A.AtLevel b) (hG : FitsAll b G) : FitsAll b (A.valid (cut b) J G) := fun c => by
  have hw := hA.wsat G hG
  have hrun : ∀ X : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U,
      (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) →
        Fits b (A.iface J G X a) := fun X hX a ha =>
    (fits_callSpec_iface (A.runSpec G) (fun X _ E e Q _ hQ => by
      rw [Claims.runSpec_spec]
      exact Fits.exists fun c => (fits_pure _ _).sep ((hG c).sep
        (Fits.forall fun v => (hA.post G hG c v).wand (hQ v)))) X hX a ha).or
      (hJ.fits X hX a ha)
  exact fits_fupd_of hw (hA.mask c) (hA.mask c)
    (fits_wpPre hw (NSet.Subset.refl _) hA.state hA.fork _
      (fun a ha => fits_pwp_of hw (NSet.Subset.refl _) hA.state hA.fork hrun ha.1 ha.2) _
      ⟨hA.mask c, hA.post G hG c⟩)

/-- A global knowledge of claims at the level `b`, over the cut at `b`, fits at `b`. -/
theorem Claims.AtLevel.fits_global [J.FitsAt (State := State) (Obs := Obs) b]
    (hA : A.AtLevel b) (hG : A.Global (cut b) J G) : FitsAll b G :=
  fits_generated (fun _ h => hA.fits_valid h) hG

/-- What is known of claims at the level `b`, over the cut at `b`, fits at `b`. -/
theorem Claims.AtLevel.fits_known [J.FitsAt (State := State) (Obs := Obs) b]
    (hA : A.AtLevel b) : FitsAll b (A.known (cut b) J) :=
  hA.fits_global Claims.global_known

/-! ## Total correctness -/

variable {lt : C → C → Prop}

/-- The total validity of a claim at a knowledge that fits at `b`, over the cut at `b`, fits at
`b`. -/
theorem Claims.AtLevel.fits_tvalid (hA : A.AtLevel b) (hG : FitsAll b G) :
    FitsAll b (A.tvalid lt (cut b) G) := fun c =>
  fits_guard fun _ => fits_twp_of (hA.wsat G hG) (NSet.Subset.refl _) hA.state hA.fork
    (hA.mask c) (hA.post G hG c)

/-- A global knowledge of total correctness of claims at the level `b`, over the cut at `b`,
fits at `b`. -/
theorem Claims.AtLevel.fits_tglobal (hA : A.AtLevel b) (hG : A.TGlobal lt (cut b) G) :
    FitsAll b G :=
  fits_generated (fun _ h => hA.fits_tvalid h) hG

/-- What is known of total correctness of claims at the level `b`, over the cut at `b`, fits at
`b`. -/
theorem Claims.AtLevel.fits_tknown (hA : A.AtLevel b) : FitsAll b (A.tknown lt (cut b)) :=
  hA.fits_tglobal Claims.tglobal_tknown

end

end NoStepIndex

end
