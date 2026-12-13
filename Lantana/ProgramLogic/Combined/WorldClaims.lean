/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Combined.Claims
public import Lantana.BaseLogic.Ranks.Names

/-! # The claims of a world

A development declares the claims about `lWP` that its world `GF` stores once
(`lwp.WorldClaims`): the bodies of the names at a knowledge, the claims at every decoder, the
rank `b` of the claims and the fit of the bodies there. The library gives the decoder at a
knowledge (`dec`, the bodies under floors), the family (`family`, `atLevel`), what is known at
`b` (`known`, `fits_known`, `known_consistent`), the invariant state there (`invGS`), the content
of a name (`dec_label`, `Global.dec_label`, `dec_label_known`, `body_stored`), introduction and
coinduction (`known_intro`, `known_coind`) and the run rules (`known_lwp`, `known_lwp_run`).
Claims at a rank are a floor of the validity, which runs over every name of the world. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (ToVal Language EvContext)
open lwp.Internal

universe u

/-- The claims of the world `GF`, indexed by `C`: the body of a name of rank `r` at a knowledge,
the claims at every decoder of a knowledge, the rank `rank` of the claims, and the fit of the
bodies at that rank at a knowledge that fits there. -/
structure lwp.WorldClaims (Expr Val : Type) [ToVal Expr Val] (GF : WorldSig.{u}) (C : Type _)
    where
  /-- The body of a name at a knowledge. -/
  body : (C → IProp GF) → (r : GF.I) → GF.Name r → IProp GF
  /-- The claims, at every decoder of a knowledge. -/
  claims : ((C → IProp GF) → DecGS (IProp GF) GF.Labels) →
    lwp.Claims Expr Val (IProp GF) GF.Labels C
  /-- The rank of the claims. -/
  rank : GF.I
  /-- At a knowledge that fits at the rank of the claims, the bodies fit there. -/
  fits_body : ∀ G, FitsAll rank G → ∀ r u, Fits rank (body G r u)

namespace lwp.WorldClaims

/-! ## The decoder and the family -/

section Decoder

variable {Expr Val : Type} [ToVal Expr Val] {GF : WorldSig.{u}} {C : Type _}
  (W : lwp.WorldClaims Expr Val GF C)

/-- The decoder at a knowledge: the body of a name of rank `r`, floored at `Rank.succ r`. -/
abbrev dec (G : C → IProp GF) : DecGS (IProp GF) GF.Labels :=
  (floorInvGS W.body G).toDecGS

/-- The family of the claims, at the decoders of the world. -/
abbrev family : lwp.Claims Expr Val (IProp GF) GF.Labels C :=
  { W.claims W.dec with dec := W.dec }

/-- The decoder at a knowledge reads the label of a name as its body, floored at the successor
of the rank of the name. -/
theorem dec_label (G : C → IProp GF) (r : GF.I) (u : GF.Name r) :
    (W.dec G).dec (GF.label r u) = floor (Rank.succ r) (W.body G r u) :=
  rfl

end Decoder

/-! ## What is known at the rank of the claims -/

section Known

variable {Expr State Event Val Ectx : Type} {GF : WorldSig.{u}} {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [ModelGS Idx GF.G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS Expr State Event Val Lv (IProp GF)]
  [TemporalInterpDec Expr State Event (IProp GF) GF.Labels]
variable {C : Type _} (W : lwp.WorldClaims Expr Val GF C)

/-- The family is at the rank of the claims. -/
def atLevel : W.family.AtLevel W.rank where
  body := W.body
  dec_eq _ := rfl
  fits_body := W.fits_body

/-- What is known at the rank of the claims. -/
abbrev known (s : Stuckness) (J : lwp.Iface Expr Val (IProp GF)) : C → IProp GF :=
  W.family.knownAt W.rank s J

/-- The invariant state at what is known: the decoder of the world there. -/
abbrev invGS (s : Stuckness) (J : lwp.Iface Expr Val (IProp GF)) : InvGS GF :=
  floorInvGS W.body (W.known s J)

/-- The global knowledges at the rank of the claims: those that the validity there generates. -/
abbrev Global (s : Stuckness) (J : lwp.Iface Expr Val (IProp GF)) (G : C → IProp GF) : Prop :=
  Lattice.Generated (W.family.validAt W.rank s J) G

variable {W} {s : Stuckness} {J J' : lwp.Iface Expr Val (IProp GF)} {G : C → IProp GF}
  {c : C} {r : GF.I} {u : GF.Name r}

/-- **What is known fits at the rank of the claims.** -/
theorem fits_known : FitsAll W.rank (W.known s J) :=
  lwp.Claims.fits_knownAt

/-- **What is known is consistent**: its claims run by the rules of
`Lantana/ProgramLogic/Knowledge/Claims.lean`. -/
theorem known_consistent : W.family.Consistent s J (W.known s J) :=
  lwp.Claims.knownAt_consistent

/-- A global knowledge fits at the rank of the claims. -/
theorem Global.fits (hG : W.Global s J G) : FitsAll W.rank G :=
  lwp.Claims.fits_generated_validAt hG

/-- **The content of a name at a global knowledge.** A name of rank `r` with
`W.rank ≤ Rank.succ r` is read as its body. -/
theorem Global.dec_label (hG : W.Global s J G) (hr : W.rank ≤ Rank.succ r) :
    (W.dec G).dec (GF.label r u) = W.body G r u :=
  W.atLevel.dec_of_fits hG.fits hr

/-- **The content of a name at what is known.** A name of rank `r` with `W.rank ≤ Rank.succ r`
is read as its body. -/
theorem dec_label_known (hr : W.rank ≤ Rank.succ r) :
    (W.dec (W.known s J)).dec (GF.label r u) = W.body (W.known s J) r u :=
  W.atLevel.dec_knownAt hr

variable (W) in
/-- At what is known, the body of a name of rank `r` with `W.rank ≤ Rank.succ r` is stored under
the label of the name. -/
instance body_stored [h : RankLe W.rank (Rank.succ r)] :
    Stored (D := W.dec (W.known s J)) (W.body (W.known s J) r u) (GF.label r u) :=
  Stored.mk (D := W.dec (W.known s J)) (dec_label_known h.le)

/-- **Introduction.** A proposition that fits at the rank of the claims entails a claim that is
known if it entails its validity at every global knowledge. -/
theorem known_intro {P : IProp GF} (hP : Fits W.rank P)
    (h : ∀ G, W.Global s J G → P ⊢ W.family.valid s J G c) : P ⊢ W.known s J c :=
  lwp.Claims.knownAt_intro hP h

/-- **Coinduction.** A family `X` that fits at the rank of the claims is known if each of its
claims is valid at every global knowledge that contains `X`. -/
theorem known_coind {X : C → IProp GF} (hX : FitsAll W.rank X)
    (h : ∀ G, W.Global s J G → (∀ c, X c ⊢ G c) → ∀ c, X c ⊢ W.family.valid s J G c) (c : C) :
    X c ⊢ W.known s J c :=
  lwp.Claims.knownAt_coind hX h c

variable {i : ThreadId} {E : CoPset} {Φ : Val → IProp GF} {g h : lwp.Hyp Expr Val (IProp GF)}

/-- **Use.** At the invariant state at what is known, a claim that is known, from its
precondition, is client code against the ambient interface. -/
theorem known_lwp (c : C) (i : ThreadId) :
    letI := W.invGS s J
    W.known s J c ∗ W.family.pre (W.known s J) c i ⊢
      lwp.client s J (i, W.family.mask c, W.family.expr c, W.family.post (W.known s J) c i) :=
  known_consistent.client c i

/-- **Running a claim that is known**, at the invariant state at what is known, at the judgment
`lWP⟨X, X⟩` where clients are proved, `X = lwpI s J' g h`, against an interface that contains
the ambient one, at a mask that contains the mask of the claim. -/
theorem known_lwp_run [J.Sub J'] (hE : W.family.mask c ⊆ E) :
    letI := W.invGS s J
    W.known s J c ∗ W.family.pre (W.known s J) c i ⊢
      (∀ v, W.family.post (W.known s J) c i v -∗ Φ v) -∗
        lWP⟨lwpI s J' g h, lwpI s J' g h⟩ (W.family.expr c) @ s; i; E {{ Φ }} :=
  known_consistent.lwp_run hE

end Known

end lwp.WorldClaims

end Lantana
