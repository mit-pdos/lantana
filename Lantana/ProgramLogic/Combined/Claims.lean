/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Knowledge.Claims
public import Lantana.BaseLogic.Ranks.Mask.FUpd
public import NoStepIndex.Model.Combined.Support
public import NoStepIndex.Model.Tower.Floor

/-! # Claims at a rank of the tower

How the claims of `Lantana/ProgramLogic/Knowledge/Claims.lean` meet the tower of worlds. The
decoder of a knowledge `G` interprets a label of rank `r` by the floor at `Rank.succ r` of its
body at `G` (`floorInterp`): it is stratified at every knowledge, and reads a native label as its
lift when the bodies do, so it is the invariant state `floorInvGS body G` at every knowledge,
whatever the knowledge mentions.

`lWP` takes its masked updates over every name of the world, so world satisfaction mentions the
invariants of every rank and the validity of a claim fits at no rank. The claims at the rank `b`
are kept as a floor (`NoStepIndex/Model/Tower/Floor.lean`): their
validity at the rank `b` is the floor of their validity (`lwp.Claims.validAt`). Validation at
the rank preserves the support of the claims at every knowledge (`lwp.Claims.fits_validAt`), so
what is known at the rank fits at `b` (`lwp.Claims.fits_knownAt`, by `fits_known`), and it is
consistent for the validity itself (`lwp.Claims.knownAt_consistent`), so every rule of the
claims runs it; a claim is made known at the rank by `lwp.Claims.knownAt_intro`,
`lwp.Claims.knownAt_coind` or `lwp.Claims.knownAt_coind_map`, against a knowledge that fits at
the rank
(`lwp.Claims.fits_generated_validAt`). A family of claims whose decoder floors bodies that fit
at a knowledge that fits at `b` (`lwp.Claims.AtLevel`) reads a label of rank `r` with
`b ≤ Rank.succ r` at what is known by its body: the floors disappear there
(`lwp.Claims.AtLevel.dec_knownAt`), and at every knowledge that fits at `b`
(`lwp.Claims.AtLevel.dec_of_fits`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)

universe u

/-! ## The decoder of a knowledge -/

section Decoder

variable {GF : WorldSig.{u}} {C : Type _}
  (body : (C → IProp GF) → (r : GF.I) → GF.U (Carrier (GRes GF.G) GF.F r) → IProp GF)

/-- The interpretation at the knowledge `G` that floors the body of a label of rank `r` at
`Rank.succ r`. -/
def floorInterp (G : C → IProp GF) (r : GF.I) (u : GF.U (Carrier (GRes GF.G) GF.F r)) :
    IProp GF :=
  floor (Rank.succ r) (body G r u)

/-- The floored interpretation is stratified at every knowledge. -/
instance stratified_floorInterp (G : C → IProp GF) : Stratified (floorInterp body G) :=
  ⟨fun _ _ => fits_floor⟩

/-- Bodies that read a native label as its lift still do under the floor. -/
instance readsNative_floorInterp (G : C → IProp GF) [ReadsNative (body G)] :
    ReadsNative (floorInterp body G) :=
  ⟨fun r p => (congrArg (floor (Rank.succ r)) (ReadsNative.read r p)).trans
    (floor_of_fits ((fits_lift r p).mono (Rank.le_succ r)))⟩

/-- The invariant state at the knowledge `G`: the floored interpretation of the bodies. -/
abbrev floorInvGS (G : C → IProp GF) [ReadsNative (body G)] : InvGS GF := ⟨floorInterp body G⟩

/-- A body that fits at the successor of its rank is its own floor there. -/
theorem floorInterp_of_fits {G : C → IProp GF} {r : GF.I} {u : GF.U (Carrier (GRes GF.G) GF.F r)}
    (h : Fits (Rank.succ r) (body G r u)) : floorInterp body G r u = body G r u :=
  floor_of_fits h

end Decoder

/-! ## Claims at a rank -/

namespace lwp.Claims

variable {Expr State Event Val Ectx : Type} {GF : WorldSig.{u}} {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [ModelGS_gen Idx GF.G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv (IProp GF)]
  [TemporalInterpDec Expr State Event (IProp GF) GF.Labels]
variable {C : Type _} (A : lwp.Claims Expr Val (IProp GF) GF.Labels C)

/-- The validity at the rank `b`: the floor at `b` of the validity. -/
def validAt (b : GF.I) (s : Stuckness) (J : lwp.CallSpec_gen Expr Val (IProp GF))
    (G : C → IProp GF) (c : C) : IProp GF :=
  floor b (A.valid s J G c)

/-- What is known at the rank `b`: what is known of the validity at `b`. -/
def knownAt (b : GF.I) (s : Stuckness) (J : lwp.CallSpec_gen Expr Val (IProp GF)) :
    C → IProp GF :=
  Lattice.known (A.validAt b s J)

variable {A} {b : GF.I} {s : Stuckness} {J : lwp.CallSpec_gen Expr Val (IProp GF)}
  {G : C → IProp GF} {c : C}

/-- **Validation at a rank preserves the support of the claims**, at every knowledge. -/
theorem fits_validAt : FitsAll b (A.validAt b s J G) := fun _ => fits_floor

/-- **What is known at a rank fits at it.** -/
theorem fits_knownAt : FitsAll b (A.knownAt b s J) :=
  fits_known fun _ _ => fits_validAt

instance knownAt_hasRank : HasRank (A.knownAt b s J c) b := ⟨fits_knownAt c⟩

/-- A knowledge that the validity at a rank generates fits at it. -/
theorem fits_generated_validAt (hG : Lattice.Generated (A.validAt b s J) G) : FitsAll b G :=
  fits_generated (fun _ _ => fits_validAt) hG

/-- What is known at a rank is consistent for the validity: its claims run by the rules of
`Lantana/ProgramLogic/Knowledge/Claims.lean`. -/
theorem knownAt_consistent : A.Consistent s J (A.knownAt b s J) := fun c =>
  (Lattice.known_consistent (V := A.validAt b s J) c).trans floor_elim

/-- **Introduction at a rank.** A proposition that fits at `b` entails a claim that is known at
`b` if it entails its validity at every knowledge that the validity at `b` generates. -/
theorem knownAt_intro {P : IProp GF} (hP : Fits b P)
    (h : ∀ G, Lattice.Generated (A.validAt b s J) G → P ⊢ A.valid s J G c) :
    P ⊢ A.knownAt b s J c :=
  NoStepIndex.known_intro fun G hG => floor_intro hP (h G hG)

/-- **Coinduction at a rank.** A family `X` that fits at `b` is known at `b` if each of its
claims is valid at every knowledge that the validity at `b` generates and that contains `X`. -/
theorem knownAt_coind {X : C → IProp GF} (hX : FitsAll b X)
    (h : ∀ G, Lattice.Generated (A.validAt b s J) G → (∀ c, X c ⊢ G c) →
      ∀ c, X c ⊢ A.valid s J G c) (c : C) :
    X c ⊢ A.knownAt b s J c :=
  Lattice.known_coind (x := X) (fun G hG hXG c => floor_intro (hX c) (h G hG hXG c)) c

/-- **Coinduction at a rank along a map of claims** `ι`: a family `X` over `C'` that fits at `b`
is known at `b` at the claims `ι c'` if each `ι c'` is valid from `X c'` at every knowledge that
the validity at `b` generates and that holds them from `X`. -/
theorem knownAt_coind_map {C' : Type _} (ι : C' → C) {X : C' → IProp GF}
    (hX : ∀ c', Fits b (X c'))
    (h : ∀ G, Lattice.Generated (A.validAt b s J) G → (∀ c', X c' ⊢ G (ι c')) →
      ∀ c', X c' ⊢ A.valid s J G (ι c')) (c' : C') :
    X c' ⊢ A.knownAt b s J (ι c') :=
  NoStepIndex.known_coind_map ι (fun G hG hXG c' => floor_intro (hX c') (h G hG hXG c')) c'

variable (A) in
/-- The family of claims `A` is at the rank `b`: its decoder at every knowledge is the floored
interpretation of bodies that read a native label as its lift (`floorInvGS`), and at a knowledge
that fits at `b` the body of a label of rank `r` with `b ≤ Rank.succ r` fits at `Rank.succ r`.
-/
structure AtLevel (b : GF.I) where
  /-- The bodies of the labels at a knowledge. -/
  body : (C → IProp GF) → (r : GF.I) → GF.U (Carrier (GRes GF.G) GF.F r) → IProp GF
  /-- The bodies read a native label as its lift. -/
  [readsNative : ∀ G, ReadsNative (body G)]
  /-- The decoder at a knowledge floors the bodies. -/
  dec_eq : ∀ G, A.dec G = (floorInvGS body G).toDecGS
  /-- At a knowledge that fits at `b`, the body of a label of rank `r` with `b ≤ Rank.succ r`
  fits at `Rank.succ r`. -/
  fits_body : ∀ G, FitsAll b G → ∀ r u, b ≤ Rank.succ r → Fits (Rank.succ r) (body G r u)

omit [Crash Expr State Event Val] in
/-- **The floors disappear at a knowledge that fits.** At a knowledge that fits at the rank `b`,
a family of claims at `b` reads a label of rank `r` with `b ≤ Rank.succ r` by its body. -/
theorem AtLevel.dec_of_fits (hA : A.AtLevel b) (hG : FitsAll b G) {r : GF.I}
    {u : GF.U (Carrier (GRes GF.G) GF.F r)} (hr : b ≤ Rank.succ r) :
    (A.dec G).dec ⟨r, u⟩ = hA.body G r u := by
  rw [hA.dec_eq]
  exact floorInterp_of_fits hA.body (hA.fits_body _ hG r u hr)

/-- **The floors disappear at what is known.** At what is known at the rank `b`, a family of
claims at `b` reads a label of rank `r` with `b ≤ Rank.succ r` by its body. -/
theorem AtLevel.dec_knownAt (hA : A.AtLevel b) {r : GF.I}
    {u : GF.U (Carrier (GRes GF.G) GF.F r)} (hr : b ≤ Rank.succ r) :
    (A.dec (A.knownAt b s J)).dec ⟨r, u⟩ = hA.body (A.knownAt b s J) r u := by
  rw [hA.dec_eq]
  exact floorInterp_of_fits hA.body (hA.fits_body _ fits_knownAt r u hr)

end lwp.Claims

end Lantana
