import NoStepIndex.Tower.WeakestPre
import NoStepIndex.Program.Claims
import NoStepIndex.Program.Total.Claims

/-! # Knowledge at a level of the tower

How consistent knowledge (`docs/consistent-knowledge.md`) meets the stratified model. The
knowledges that fit at a rank `b` (`FitsAll b`) are closed under the meets of the lattice of
families (`FitsAll.sInf`), so they are a class of admissible knowledges under which what is
known stays admissible: for any validity `V` that fits at `b` at the knowledges that fit at `b`,
what is known among them fits at `b` (`fits_known`), hence is consistent (`known_elim`). A
proposition that fits at `b = Rank.succ r` is the body of an application label of rank `r`
(`Stratified`, `NoStepIndex/Tower/Decoder.lean`): what is known at a level is stored one rank
below it. The tower orders the levels and each level closes its own knowledge; a level uses the
knowledge of the levels below it as it is, with no quantification (`Lattice.knownStrat`).

For claims about code (`Claims`, `NoStepIndex/Program/Claims.lean`): a family of claims is *at
the level `b`* (`Claims.AtLevel`) when, at every knowledge that fits at `b`, world satisfaction
over the cut at `b` at the decoder of that knowledge fits at `b`, and so do the postconditions;
the masks lie below `b` and the program parameters fit at `b`. Then

* the validity of a claim at a knowledge that fits, against an ambient interface that preserves
  fitting, fits at `b` (`Claims.AtLevel.fits_valid`): it is a step into a weakest precondition
  over the cut at `b`;
* so what is known at the level `b` (`Claims.knownAt`) fits at `b`
  (`Claims.AtLevel.fits_knownAt`): it is a global knowledge of the level
  (`Claims.AtLevel.globalAt_knownAt`), it is consistent, and a claim of it is a weakest
  precondition at the level `b` against the ambient interface, over the decoder that this
  knowledge defines (`Claims.AtLevel.knownAt_pwp`, `Claims.AtLevel.knownAt_gwp_run`);
* a claim is established against an arbitrary global knowledge of the level (`Claims.GlobalAt`:
  it fits at `b` and contains what is known; `Claims.knownAt_intro`, `Claims.knownAt_coind`).

A weakest precondition over the cut at `Rank.succ r` opens the invariants of rank `r`. So an
invariant of rank `r` holds claims whose weakest preconditions open the invariants of rank `r`,
that invariant included: the claims of `Claims.knownAt` are stored at the rank that they open.

The same holds of the claims of total correctness (`NoStepIndex/Program/Total/Claims.lean`):
`Claims.tknownAt` fits at `b` (`Claims.AtLevel.fits_tknownAt`), and over a well-founded order of
the claims a claim of it is a total weakest precondition at the level `b`
(`Claims.AtLevel.tknownAt_twp`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}
variable {C : Type _} {b : I}

/-! ## The knowledges that fit -/

/-- The knowledge `G` fits at `b`: the admissible knowledges of the level `b`. -/
def FitsAll (b : I) (G : C → IProp I B U) : Prop := ∀ c, Fits b (G c)

/-- The knowledges that fit at `b` are closed under the meets of the lattice of families. -/
theorem FitsAll.sInf {s : (C → IProp I B U) → Prop} (h : ∀ X, s X → FitsAll b X) :
    FitsAll b (Lattice.sInf s) := fun c =>
  fits_sInf_apply (G := fun _ => True) (fun X hX c _ => h X hX c) c trivial

/-- **What is known at a level fits at it.** For a validity that fits at `b` at the knowledges
that fit at `b`, what is known among those knowledges fits at `b`: it is admissible. -/
theorem fits_known {V : (C → IProp I B U) → C → IProp I B U}
    (hV : ∀ G, FitsAll b G → FitsAll b (V G)) : FitsAll b (known (FitsAll b) V) :=
  known_mem (S := FitsAll b) (fun _ h => FitsAll.sInf h) hV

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
  {J : Iface (IProp I B U) (IName I) Expr Val}

/-- The validity of a claim at a knowledge that fits at `b`, over the cut at `b` and against an
ambient interface that preserves fitting at `b`, fits at `b`. -/
theorem Claims.AtLevel.fits_valid [hJ : J.FitsAt (State := State) (Obs := Obs) b]
    (hA : A.AtLevel b) {G : C → IProp I B U} (hG : FitsAll b G) :
    FitsAll b (A.valid (cut b) J G) := fun c => by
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

variable (A b) in
/-- What is known at the level `b` against the ambient interface `J`: the claims that are valid,
over the cut at `b`, at every knowledge above it that fits at `b`. -/
def Claims.knownAt (J : Iface (IProp I B U) (IName I) Expr Val) : C → IProp I B U :=
  A.known (cut b) J (FitsAll b)

variable (A b) in
/-- A global knowledge of the level `b`: it fits at `b` and contains what is known at `b`. A
claim is proved against an arbitrary one. -/
abbrev Claims.GlobalAt (J : Iface (IProp I B U) (IName I) Expr Val) (G : C → IProp I B U) :
    Prop :=
  Global (FitsAll b) (A.valid (cut b) J) G

/-- A global knowledge of the level `b` fits at `b`. -/
theorem Claims.GlobalAt.fits {G : C → IProp I B U} (h : A.GlobalAt b J G) : FitsAll b G := h.adm

/-- A global knowledge of the level `b` contains what is known at `b`. -/
theorem Claims.GlobalAt.le {G : C → IProp I B U} (h : A.GlobalAt b J G) (c : C) :
    A.knownAt b J c ⊢ G c :=
  h.known_le c

/-- What is known at the level `b` fits at `b`: it is admissible. -/
theorem Claims.AtLevel.fits_knownAt [J.FitsAt (State := State) (Obs := Obs) b]
    (hA : A.AtLevel b) : FitsAll b (A.knownAt b J) :=
  fits_known fun _ hG => hA.fits_valid hG

/-- What is known at the level `b` is a global knowledge of the level. -/
theorem Claims.AtLevel.globalAt_knownAt [J.FitsAt (State := State) (Obs := Obs) b]
    (hA : A.AtLevel b) : A.GlobalAt b J (A.knownAt b J) :=
  Global.self hA.fits_knownAt

/-- What is known at the level `b` is consistent. -/
theorem Claims.AtLevel.knownAt_consistent [J.FitsAt (State := State) (Obs := Obs) b]
    (hA : A.AtLevel b) : A.Consistent (cut b) J (A.knownAt b J) :=
  Claims.known_consistent hA.fits_knownAt

/-- **Use.** A claim that is known at the level `b` is a weakest precondition for its expression
over the cut at `b`, against the ambient interface, over the decoder at what is known. -/
theorem Claims.AtLevel.knownAt_pwp [J.FitsAt (State := State) (Obs := Obs) b] [J.PersFrame]
    (hA : A.AtLevel b) {c : C} :
    A.knownAt b J c ⊢ pwp (cut b) (A.dec (A.knownAt b J)) J ⊥ (A.mask c) (A.expr c)
      (A.post (A.knownAt b J) c) :=
  Claims.known_pwp hA.fits_knownAt

/-- **Use, in a proof.** A claim that is known at the level `b` is run at all hypotheses,
against any interface that contains the ambient one. -/
theorem Claims.AtLevel.knownAt_gwp_run [J.FitsAt (State := State) (Obs := Obs) b] [J.PersFrame]
    (hA : A.AtLevel b) {J' : Iface (IProp I B U) (IName I) Expr Val}
    {r g : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U} {E : NSet (IName I)}
    {Φ : Val → IProp I B U} {c : C} (hJ : J ≤ J') (hE : NSet.Subset (A.mask c) E) :
    A.knownAt b J c ∗ (∀ v, A.post (A.knownAt b J) c v -∗ Φ v) ⊢
      gwp (cut b) (A.dec (A.knownAt b J)) J' r g E (A.expr c) Φ :=
  Claims.known_gwp_run hA.fits_knownAt hJ hE

/-- **Introduction.** A claim that is valid over the cut at `b` at every global knowledge of the
level is known. -/
theorem Claims.knownAt_intro {P : IProp I B U} {c : C}
    (h : ∀ G, A.GlobalAt b J G → P ⊢ A.valid (cut b) J G c) : P ⊢ A.knownAt b J c :=
  Claims.known_intro h

/-- **Coinduction.** A family `X` of claims is known at the level `b` if each of them is valid
at every global knowledge of the level that contains `X`. -/
theorem Claims.knownAt_coind {X : C → IProp I B U}
    (h : ∀ G, A.GlobalAt b J G → (∀ c, X c ⊢ G c) → ∀ c, X c ⊢ A.valid (cut b) J G c) (c : C) :
    X c ⊢ A.knownAt b J c :=
  Claims.known_coind h c

/-! ## Total correctness -/

variable {lt : C → C → Prop}

/-- The total validity of a claim at a knowledge that fits at `b`, over the cut at `b`, fits at
`b`. -/
theorem Claims.AtLevel.fits_tvalid (hA : A.AtLevel b) {G : C → IProp I B U} (hG : FitsAll b G) :
    FitsAll b (A.tvalid lt (cut b) G) := fun c =>
  fits_guard fun _ => fits_twp_of (hA.wsat G hG) (NSet.Subset.refl _) hA.state hA.fork
    (hA.mask c) (hA.post G hG c)

variable (A b) in
/-- What is known of total correctness at the level `b`, for the order `lt` of the claims. -/
def Claims.tknownAt (lt : C → C → Prop) : C → IProp I B U := A.tknown lt (cut b) (FitsAll b)

variable (A b) in
/-- A global knowledge of total correctness of the level `b`: it fits at `b` and contains what is
known of total correctness at `b`. -/
abbrev Claims.TGlobalAt (lt : C → C → Prop) (G : C → IProp I B U) : Prop :=
  Global (FitsAll b) (A.tvalid lt (cut b)) G

/-- A global knowledge of total correctness of the level `b` fits at `b`. -/
theorem Claims.TGlobalAt.fits {G : C → IProp I B U} (h : A.TGlobalAt b lt G) : FitsAll b G :=
  h.adm

/-- A global knowledge of total correctness of the level `b` contains what is known. -/
theorem Claims.TGlobalAt.le {G : C → IProp I B U} (h : A.TGlobalAt b lt G) (c : C) :
    A.tknownAt b lt c ⊢ G c :=
  h.known_le c

/-- What is known of total correctness at the level `b` fits at `b`. -/
theorem Claims.AtLevel.fits_tknownAt (hA : A.AtLevel b) : FitsAll b (A.tknownAt b lt) :=
  fits_known fun _ hG => hA.fits_tvalid hG

/-- What is known of total correctness at the level `b` is a global knowledge of the level. -/
theorem Claims.AtLevel.tglobalAt_tknownAt (hA : A.AtLevel b) :
    A.TGlobalAt b lt (A.tknownAt b lt) :=
  Global.self hA.fits_tknownAt

/-- **Use.** Over a well-founded order of the claims, a claim that is known of total correctness
at the level `b` is a total weakest precondition for its expression over the cut at `b`, over
the decoder at what is known. -/
theorem Claims.AtLevel.tknownAt_twp (hA : A.AtLevel b) (hwf : WellFounded lt) (c : C) :
    A.tknownAt b lt c ⊢ twp (cut b) (A.dec (A.tknownAt b lt)) (A.mask c) (A.expr c)
      (A.post (A.tknownAt b lt) c) :=
  Claims.tknown_twp hwf hA.fits_tknownAt c

/-- **Elimination at a global knowledge.** A claim that is known of total correctness is a total
weakest precondition at every global knowledge of the level at which the claims below it are
runnable. -/
theorem Claims.TGlobalAt.tknownAt_twp {G : C → IProp I B U} {c : C} (hG : A.TGlobalAt b lt G)
    (h : A.RunsBelow lt (cut b) G c) :
    A.tknownAt b lt c ⊢ twp (cut b) (A.dec G) (A.mask c) (A.expr c) (A.post G c) :=
  Claims.tknown_twp_of_global hG h

/-- **Introduction.** A claim is known of total correctness at the level `b` if, at every global
knowledge of the level at which the claims below it are runnable, its expression satisfies the
total weakest precondition over the cut at `b`. -/
theorem Claims.tknownAt_intro {P : IProp I B U} {c : C}
    (h : ∀ G, A.TGlobalAt b lt G → A.RunsBelow lt (cut b) G c →
      P ⊢ twp (cut b) (A.dec G) (A.mask c) (A.expr c) (A.post G c)) :
    P ⊢ A.tknownAt b lt c :=
  Claims.tknown_intro h

/-- **Coinduction on the knowledge.** A family `X` of claims is known of total correctness at
the level `b` if each of them satisfies the total weakest precondition at every global
knowledge of the level that contains `X` and at which the claims below it are runnable. -/
theorem Claims.tknownAt_coind {X : C → IProp I B U}
    (h : ∀ G, A.TGlobalAt b lt G → (∀ c, X c ⊢ G c) → ∀ c, A.RunsBelow lt (cut b) G c →
        X c ⊢ twp (cut b) (A.dec G) (A.mask c) (A.expr c) (A.post G c)) (c : C) :
    X c ⊢ A.tknownAt b lt c :=
  Claims.tknown_coind h c

end

end NoStepIndex

end
