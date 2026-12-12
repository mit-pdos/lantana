/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Foundations.Claims
public import Lantana.ProgramLogic.Combined.Claims
public import Lantana.BaseLogic.Ranks.Mask.Invariants

/-! # Claims at a rank of the tower

The claims of `LantanaTest/Foundations/Claims.lean` in the tower of worlds, at a rank. The claim
is stored under the name `u₀` of rank `r`; the decoder at a knowledge `G` floors the body
`□ G ()` of every name at the successor of its rank (`towerDec`, `floorInvGS`), so it is
stratified at every knowledge, and the content of the invariant is `floor (Rank.succ r) (□ G ())`
(`towerDec_read`), which holds the claim (`floor_elim`). The family is at the rank `Rank.succ r`
(`towerAtLevel`): what is known at that rank fits there, the floor of the content disappears at
it (`tower_dec_knownAt`), and the claim is known at it from the handle of the invariant, which
has the rank `Rank.succ r` (`tower_knownAt`). A thread allocates the invariant with the claim
that is known at the rank and runs the loop at the decoder there (`tower_loop_lwp`). -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.ClaimsTower

open Iris Iris.BI Lantana NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)
open LantanaTest.Foundations.Claims (loopClaims loop_valid loop_lwp_of)

universe u

variable {GF : WorldSig.{u}}

/-- The body of every name at a knowledge: the claim of the knowledge. -/
abbrev towerBody (G : Unit → IProp GF) (r : GF.I) (_ : GF.U (Carrier (GRes GF.G) GF.F r)) :
    IProp GF :=
  iprop(□ G ())

/-- The decoder at a knowledge: the floored interpretation of the bodies. -/
abbrev towerDec (G : Unit → IProp GF) : DecGS (IProp GF) (Label GF.I (GRes GF.G) GF.F GF.U) :=
  (floorInvGS towerBody G).toDecGS

/-- The content of an invariant of rank `r` at a knowledge: the claim, floored at the successor
of `r`. -/
abbrev towerContent (r : GF.I) (G : Unit → IProp GF) : IProp GF :=
  floor (Rank.succ r) iprop(□ G ())

/-- The decoder reads the name `u₀` of rank `r` as the content at `r`, by definition. -/
theorem towerDec_read (r : GF.I) (u₀ : GF.U (Carrier (GRes GF.G) GF.F r)) (G : Unit → IProp GF) :
    (towerDec G).dec ⟨r, .inr u₀⟩ = towerContent r G :=
  rfl

/-- The handle of an invariant whose label has the rank `r` fits at `Rank.succ r`. -/
theorem fits_invL (N : Namespace) (c : Label GF.I (GRes GF.G) GF.F GF.U) :
    Fits (Rank.succ c.1) (Mask.invL (PROP := IProp GF) N c) := by
  rw [Mask.invL_eq_nspace]
  exact fits_inv (nspace_subset_cut (Rank.lt_succ c.1))

variable {Expr State Event Val Ectx : Type} {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [ModelGS Idx GF.G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS Expr State Event Val Lv (IProp GF)]
  [TemporalInterp Expr State Event (IProp GF)]
variable [Inhabited State] (r : GF.I) (u₀ : GF.U (Carrier (GRes GF.G) GF.F r))
  (ς : ThreadId → Expr → IProp GF) [∀ i, PureExecSI (Ectx := Ectx) ς i]
  (loop : Expr) [Language.PureExec True 1 loop loop] (hloop : toVal loop = none)
  (hkeep : ∀ i (e e' : Expr), Language.PurePrimStep e e' → KeepsCrashed (Ectx := Ectx) i e)
  (hng : ∀ i (e e' : Expr), Language.PurePrimStep e e' →
    NeverGranted (Ectx := Ectx) (Idx := Idx) i e)
  (N : Namespace) {s : Stuckness}

/-- The family is at the rank `Rank.succ r`: its decoder floors the bodies, and a body is the
claim of the knowledge, which fits where the knowledge fits. -/
def towerAtLevel : (loopClaims towerDec ς loop hloop).AtLevel (Rank.succ r) where
  body := towerBody
  dec_eq _ := rfl
  fits_body _ hG _ _ := (hG ()).intuitionistically

omit [Inhabited State] [∀ i, PureExecSI (Ectx := Ectx) ς i]
  [Language.PureExec True 1 loop loop] in
/-- **The floor disappears at what is known at the rank**: the decoder there reads the name
`u₀` as the claim that is known. -/
theorem tower_dec_knownAt :
    (towerDec ((loopClaims towerDec ς loop hloop).knownAt (Rank.succ r) s ∅)).dec ⟨r, .inr u₀⟩ =
      iprop(□ (loopClaims towerDec ς loop hloop).knownAt (Rank.succ r) s ∅ ()) :=
  (towerAtLevel r ς loop hloop).dec_knownAt (Rank.le_refl _)

include hkeep hng in
/-- **The claim is known at the rank** `Rank.succ r` from the handle of the invariant, which fits
there. -/
theorem tower_knownAt :
    Mask.invL N ⟨r, .inr u₀⟩ ⊢
      (loopClaims towerDec ς loop hloop).knownAt (Rank.succ r) s ∅ () :=
  lwp.Claims.knownAt_intro (fits_invL N ⟨r, .inr u₀⟩) fun G _ =>
    loop_valid towerDec ⟨r, .inr u₀⟩ (towerContent r) (towerDec_read r u₀)
      (fun _ => floor_elim.trans intuitionistically_elim) ς loop hloop hkeep hng N G

include u₀ hkeep hng N in
/-- **The claim is run at the rank.** At the decoder at what is known at `Rank.succ r`, a thread
allocates the invariant of rank `r` with the claim that is known there and runs the loop by the
plain judgment. -/
theorem tower_loop_lwp (i : ThreadId) :
    letI := towerDec ((loopClaims towerDec ς loop hloop).knownAt (Rank.succ r) s ∅)
    ς i loop ∗ thCarriers i ∅ ⊢ lWP loop @ s; i; ⊤ {{ (fun _ => iprop(True)) }} :=
  loop_lwp_of towerDec ⟨r, .inr u₀⟩ (towerContent r) (towerDec_read r u₀) ς loop hloop N _
    lwp.Claims.knownAt_consistent (tower_knownAt r u₀ ς loop hloop hkeep hng N)
    (by rw [← towerDec_read r u₀, tower_dec_knownAt r u₀ ς loop hloop]) i

end LantanaTest.Foundations.ClaimsTower
