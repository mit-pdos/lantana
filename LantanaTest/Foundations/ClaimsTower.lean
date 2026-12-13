/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Foundations.Claims
public import Lantana.ProgramLogic.Combined.WorldClaims
public import Lantana.BaseLogic.Ranks.Mask.Invariants

/-! # Claims at a rank of the tower

The claims of `LantanaTest/Foundations/Claims.lean` in the tower of worlds, as the claims of a
world at the rank `Rank.succ r` (`loopWorld`): the body of every name at a knowledge is the claim
of the knowledge, which fits where the knowledge fits. The claim is stored under the name `u₀` of
rank `r`, whose content at a knowledge is its body floored at `Rank.succ r`
(`lwp.WorldClaims.dec_label`), which holds the claim (`floor_elim`). The claim is known at the
rank from the handle of the invariant, which fits there (`tower_knownAt`), and a thread allocates
the invariant with the claim that is known and runs the loop at the invariant state at what is
known (`tower_loop_lwp`). -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.ClaimsTower

open Iris Iris.BI Lantana NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)
open LantanaTest.Foundations.Claims (loopClaims loop_valid loop_lwp_of)

universe u

variable {GF : WorldSig.{u}}
variable {Expr State Event Val Ectx : Type} {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [ModelGS Idx GF.G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS Expr State Event Val Lv (IProp GF)]
  [TemporalInterpDec Expr State Event (IProp GF) GF.Labels]
variable [Inhabited State] (r : GF.I) (u₀ : GF.NameAt r)
  (ς : ThreadId → Expr → IProp GF) [∀ i, PureExecSI (Ectx := Ectx) ς i]
  (loop : Expr) [Language.PureExec True 1 loop loop] (hloop : toVal loop = none)
  (hkeep : ∀ i (e e' : Expr), Language.PurePrimStep e e' → KeepsCrashed (Ectx := Ectx) i e)
  (hng : ∀ i (e e' : Expr), Language.PurePrimStep e e' →
    NeverGranted (Ectx := Ectx) (Idx := Idx) i e)
  (N : Namespace) {s : Stuckness}

/-- The claims of the world: the loop, at the rank `Rank.succ r`. The body of every name at a
knowledge is the claim of the knowledge. -/
def loopWorld : lwp.WorldClaims Expr Val GF Unit (Rank.succ r) where
  body G _ _ := iprop(□ G ())
  claims dec := loopClaims dec ς loop hloop
  fits_body _ hG _ _ := (hG ()).intuitionistically

include hkeep hng in
/-- **The claim is known at the rank** `Rank.succ r` from the handle of the invariant, which fits
there. -/
theorem tower_knownAt :
    Mask.invL N (GF.label r u₀) ⊢ (loopWorld r ς loop hloop).known s ∅ () :=
  lwp.WorldClaims.known_intro HasRank.fits fun G _ =>
    loop_valid _ _ (fun G => floor (Rank.succ r) iprop(□ G ()))
      ((loopWorld r ς loop hloop).dec_label · r u₀)
      (fun _ => floor_elim.trans intuitionistically_elim) ς loop hloop hkeep hng N G

include u₀ hkeep hng N in
/-- **The claim is run at the rank.** At the invariant state at what is known at `Rank.succ r`, a
thread allocates the invariant of rank `r` with the claim that is known there and runs the loop
by the plain judgment. -/
theorem tower_loop_lwp (i : ThreadId) :
    letI := (loopWorld r ς loop hloop).invGS s ∅
    ς i loop ∗ thCarriers i ∅ ⊢ lWP loop @ s; i; ⊤ {{ (fun _ => iprop(True)) }} :=
  loop_lwp_of _ _ (fun G => floor (Rank.succ r) iprop(□ G ()))
    ((loopWorld r ς loop hloop).dec_label · r u₀) ς loop hloop N _
    lwp.WorldClaims.known_consistent (tower_knownAt r u₀ ς loop hloop hkeep hng N)
    (floor_intro (lwp.WorldClaims.fits_known ()).intuitionistically .rfl) i

end LantanaTest.Foundations.ClaimsTower
