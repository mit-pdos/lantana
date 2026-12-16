/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Combined.Claims
public import Lantana.ProgramLogic.Ranks.AtWorld
public import Lantana.BaseLogic.Ranks.Names

/-! # The claims of a world

A development declares once the claims about `lWP` that its world `GF` stores, at a rank `b`
(`lwp.WorldClaims`): the bodies of the labels at a knowledge, the claims at every decoder, and the
fit of the bodies at a knowledge that fits at `b`. The decoder at a knowledge floors the bodies;
at what is known, and at a global knowledge, a label is read as its body. A claim is made known by
the rules of claims at a rank (`lwp.Claims.knownAt_intro`, `lwp.Claims.knownAt_coind_map`); see
`Lantana/ProgramLogic/Combined/Claims.lean`. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (ToVal Language EvContext)

universe u

/-- The claims of the world `GF` at the rank `b`, indexed by `C`: the body of a label of rank `r`
at a knowledge, which reads a native label as its lift, the claims at every decoder of a
knowledge, and the fit of the bodies at a knowledge that fits at `b`. -/
structure lwp.WorldClaims (Expr Val : Type) [ToVal Expr Val] (GF : WorldSig.{u}) (C : Type _)
    (b : GF.I) where
  /-- The body of a label at a knowledge. -/
  body : (C → IProp GF) → (r : GF.I) → GF.LabelAt r → IProp GF
  /-- The body reads a native label as its lift. -/
  [readsNative : ∀ G, ReadsNative (body G)]
  /-- The claims, at every decoder of a knowledge. -/
  claims : ((C → IProp GF) → DecGS (IProp GF) GF.Labels) →
    lwp.Claims Expr Val (IProp GF) GF.Labels C
  /-- At a knowledge that fits at `b`, the body of a label of rank `r` with `b ≤ Rank.succ r`
  fits at `Rank.succ r`. -/
  fits_body : ∀ G, FitsAll b G → ∀ r u, b ≤ Rank.succ r → Fits (Rank.succ r) (body G r u)

attribute [instance] lwp.WorldClaims.readsNative

namespace lwp.WorldClaims

/-! ## The decoder and the family -/

section Decoder

variable {Expr Val : Type} [ToVal Expr Val] {GF : WorldSig.{u}} {C : Type _} {b : GF.I}
  (W : lwp.WorldClaims Expr Val GF C b)

/-- The decoder at a knowledge: the body of a label of rank `r`, floored at `Rank.succ r`. -/
abbrev dec (G : C → IProp GF) : DecGS (IProp GF) GF.Labels :=
  (floorInvGS W.body G).toDecGS

/-- The family of the claims, at the decoders of the world. -/
abbrev family : lwp.Claims Expr Val (IProp GF) GF.Labels C :=
  { W.claims W.dec with dec := W.dec }

/-- The decoder at a knowledge reads a label as its body, floored at the successor of the rank of
the label. -/
theorem dec_label (G : C → IProp GF) (r : GF.I) (u : GF.LabelAt r) :
    (W.dec G).dec (GF.label r u) = floor (Rank.succ r) (W.body G r u) :=
  rfl

end Decoder

/-! ## What is known at the rank `b` -/

section Known

variable {Expr State Event Val Ectx : Type} {GF : WorldSig.{u}}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [ModelGS Idx GF] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS Expr State Event Val GF]
  [TemporalInterpDec Expr State Event (IProp GF) GF.Labels]
variable {C : Type _} {b : GF.I} (W : lwp.WorldClaims Expr Val GF C b)

/-- The decoder of the family floors bodies that fit above the rank `b`. -/
def floorsAt : W.family.FloorsAt b where
  body := W.body
  dec_eq _ := rfl
  fits_body := W.fits_body

/-- What is known at the rank `b`. -/
abbrev known (s : Stuckness) (J : lwp.CallSpec Expr Val GF) : C → IProp GF :=
  W.family.knownAt b s J

/-- The invariant state at what is known: the decoder of the world there. -/
abbrev invGS (s : Stuckness) (J : lwp.CallSpec Expr Val GF) : InvGS GF :=
  floorInvGS W.body (W.known s J)

/-- The global knowledges at the rank `b`: those that the validity at `b` generates. -/
abbrev Global (s : Stuckness) (J : lwp.CallSpec Expr Val GF) (G : C → IProp GF) : Prop :=
  Lattice.Generated (W.family.validAt b s J) G

variable {W} {s : Stuckness} {J J' : lwp.CallSpec Expr Val GF} {G : C → IProp GF}
  {c : C} {r : GF.I} {u : GF.LabelAt r}

/-- **What is known fits at the rank `b`.** -/
theorem fits_known : FitsAll b (W.known s J) :=
  lwp.Claims.fits_knownAt

/-- **What is known is consistent**: its claims run by the rules of
`Lantana/ProgramLogic/Knowledge/Claims.lean`. -/
theorem known_consistent : W.family.Consistent s J (W.known s J) :=
  lwp.Claims.knownAt_consistent

/-- A global knowledge fits at the rank `b`. -/
theorem Global.fits (hG : W.Global s J G) : FitsAll b G :=
  lwp.Claims.fits_generated_validAt hG

/-- **The content of a label at a global knowledge.** A label of rank `r` with
`b ≤ Rank.succ r` is read as its body. -/
theorem Global.dec_label (hG : W.Global s J G) (hr : b ≤ Rank.succ r) :
    (W.dec G).dec (GF.label r u) = W.body G r u :=
  W.floorsAt.dec_of_fits hG.fits hr

/-- **The content of a label at what is known.** A label of rank `r` with `b ≤ Rank.succ r` is
read as its body. -/
theorem dec_label_known (hr : b ≤ Rank.succ r) :
    (W.dec (W.known s J)).dec (GF.label r u) = W.body (W.known s J) r u :=
  W.floorsAt.dec_knownAt hr

variable (W) in
/-- At what is known, the body of a label of rank `r` with `b ≤ Rank.succ r` is stored under the
label. -/
instance body_stored [h : RankLe b (Rank.succ r)] :
    Stored (D := W.dec (W.known s J)) (W.body (W.known s J) r u) (GF.label r u) :=
  Stored.mk (D := W.dec (W.known s J)) (dec_label_known h.le)

variable {i : ThreadId} {E : CoPset} {Φ : Val → IProp GF} {g h : lwp.Hyp Expr Val GF}

/-- **Use.** At the invariant state at what is known, a claim that is known, from its
precondition, is client code against the ambient call specification. -/
theorem known_lwp (c : C) (i : ThreadId) :
    letI := W.invGS s J
    W.known s J c ∗ W.family.pre (W.known s J) c i ⊢
      lwp.client s J (i, W.family.mask c, W.family.expr c, W.family.post (W.known s J) c i) :=
  known_consistent.client c i

/-- **Running a claim that is known**, at the invariant state at what is known, against a call
specification that contains the ambient one, at all hypotheses, at a mask that contains the mask
of the claim. -/
theorem known_lwp_run [J.Sub J'] (hE : W.family.mask c ⊆ E) :
    letI := W.invGS s J
    W.known s J c ∗ W.family.pre (W.known s J) c i ⊢
      (∀ v, W.family.post (W.known s J) c i v -∗ Φ v) -∗
        lWP[J']⟨g, h⟩ (W.family.expr c) @ s; i; E {{ Φ }} :=
  known_consistent.lwp_run hE

end Known

end lwp.WorldClaims

end Lantana
