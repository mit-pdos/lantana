import NoStepIndex.Model.InvTower.Below
import NoStepIndex.Model.InvTower.WorldOrder
import NoStepIndex.Model.Tower.FitsFix
import NoStepIndex.ProgramLogic.Judgment.World
import NoStepIndex.ProgramLogic.Judgment.CallSpec
import NoStepIndex.ProgramLogic.Judgment.Total.Judgment

/-! # Weakest preconditions over the names below a rank

The weakest preconditions of `ProgramLogic/Judgment/Judgment.lean` over the names below `b`
(`below b`, `Model/InvTower/Below.lean`), at a decoder of the tower. This file builds on the model
side (world satisfaction and masked updates over the names below `b` fit at `b`, `fits_wsat`,
`fits_fupd`; masks below a rank, `MaskBelow`; rank inference for masked updates,
`HasRank.fupd`) and on the fixed-point lemmas of `Model/Tower/FitsFix.lean`:

* reuse over the names below a larger rank (`gwp_below_mono`), from `gwp_mono_domain`
  (`ProgramLogic/Judgment/World.lean`); and over the names below a larger rank, against a larger
  interface, at a larger mask and at any hypothesis (`pwp_weaken_below`), from the extensions of
  worlds of the tower (`Model/InvTower/WorldOrder.lean`);
* a configuration (a mask, an expression and a postcondition) is *below* `b` when its mask lies
  below `b` and its postcondition fits at `b` (`ConfBelow`), and a family of configurations fits
  at `b` when it fits at `b` at every configuration below `b` (`FitsConf`). A call specification
  *preserves fitting* at `b` (`CallSpec.FitsAt J b`) when, for a family that fits at `b`, its
  calls at a configuration below `b` fit at `b`; the empty one does, and so does the union of two
  that do (`CallSpec.FitsAt.empty`, `CallSpec.FitsAt.union`).
  The step functional preserves the families that fit at `b` (`fits_wpPre`), and so do a call of
  a call specification that preserves fitting (`fits_call`) and one step of the weakest
  precondition against it (`fits_wpStep`);
* weakest preconditions over the names below `b` fit at `b` (`fits_pwp_of`, `fits_twp_of`), for a
  state interpretation and a postcondition of forked threads that fit at `b` and, for `pwp`, at
  the empty hypothesis, against an interface that preserves fitting at `b`. There `pwp` is the
  greatest fixed point of its step (`pwp_eq_gfp`); at another hypothesis it is not (its closure
  quantifies over intermediate postconditions, which need not fit);
* rank inference (`HasRank`, `Model/Tower/HasRank.lean`) for weakest preconditions over
  `below a`: the rank found is the maximum of `a`, of the rank of the program parameters
  (`ProgramRank`) and of the rank of the postcondition, provided the mask is below `a`
  (`MaskBelow`), the decoder fits below `a` (`DecBelow`) and, for `pwp`, the interface preserves
  fitting at the rank found (`HasRank.pwp`, `HasRank.twp`).

So a weakest precondition over the names below `b` can be stored in an invariant at `b` or
above. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## Reuse over the names below a larger rank -/

section BelowMono

variable {d : Label I B GF U → IProp I B GF} {a b : I}
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val] {E : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B GF}
  {J : CallSpec (IProp I B GF) (IName I) Expr Val}
  {r g : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF}

/-- A weakest precondition over the names below a rank is one over the names below any larger
rank, at all hypotheses. -/
theorem gwp_below_mono (h : a ≤ b) : gwp (below a) d J r g E e Φ ⊢ gwp (below b) d J r g E e Φ :=
  gwp_mono_domain (below_mono h)

end BelowMono

section weaken

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {d : Label I B GF U → IProp I B GF} {J J' : CallSpec (IProp I B GF) (IName I) Expr Val}
  {X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF} {b b' : I}
  {E E' : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B GF}

/-- A weakest precondition over the names below a rank is one over the names below any larger
rank, against any larger interface, at any larger mask and at any hypothesis. -/
theorem pwp_weaken_below (h : b ≤ b') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp (below b) d J ⊥ E e Φ ⊢ pwp (below b') d J' X E' e Φ :=
  pwp_weaken (subWorld_below h) hJ hE

end weaken

/-! ## Configurations below a rank -/

section Conf

variable {Expr Val : Type _}

/-- The configuration `a` (a mask, an expression and a postcondition) is below `b`: its mask lies
below `b` and its postcondition fits at `b`. -/
def ConfBelow (b : I) (a : NSet (IName I) × Expr × (Val → IProp I B GF)) : Prop :=
  NSet.Subset a.1 (below b) ∧ ∀ v, Fits b (a.2.2 v)

/-- The family `X` fits at `b` at every configuration below `b`. -/
def FitsConf (b : I) (X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF) : Prop :=
  ∀ a, ConfBelow b a → Fits b (X a)

end Conf

/-! ## Call specifications that preserve fitting -/

section fitsAt

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] {b : I}

/-- The call specification `J` preserves fitting at `b`: for a family that fits at `b`, a call at
a configuration below `b` fits at `b`. This is the hypothesis on the interface of `fits_pwp_of`. -/
class CallSpec.FitsAt (J : CallSpec (IProp I B GF) (IName I) Expr Val) (b : I) : Prop where
  /-- The specification preserves fitting at `b`. -/
  fits : ∀ X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF, FitsConf b X →
    ∀ E e Q, ConfBelow b (E, e, Q) → Fits b (J.spec X E e Q)

/-- The empty call specification preserves fitting at every rank. -/
instance CallSpec.FitsAt.empty (b : I) :
    (∅ : CallSpec (IProp I B GF) (IName I) Expr Val).FitsAt b where
  fits _ _ _ _ _ _ := fits_false b

/-- The union of two call specifications that preserve fitting at `b` preserves fitting at `b`. -/
instance CallSpec.FitsAt.union {C C' : CallSpec (IProp I B GF) (IName I) Expr Val}
    [hC : C.FitsAt b] [hC' : C'.FitsAt b] : (C ∪ C').FitsAt b where
  fits X hX E e Q ha := (hC.fits X hX E e Q ha).or (hC'.fits X hX E e Q ha)

/-- A call of a call specification that preserves fitting at `b` preserves the families that fit
at `b`. -/
theorem fits_call {J : CallSpec (IProp I B GF) (IName I) Expr Val} (hJ : J.FitsAt b)
    (X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF) (hX : FitsConf b X) :
    FitsConf b (J.call X) := by
  rintro ⟨E, e, Φ⟩ ha
  rw [CallSpec.call_eq]
  exact Fits.exists fun ctx => Fits.exists fun e' => (fits_pure _ _).sep
    (hJ.fits X hX E e' _ ⟨ha.1, fun v => hX _ ha⟩)

end fitsAt

/-! ## Weakest preconditions -/

section WeakestPre

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {b : I} {S E : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {e : Expr}
  {Φ : Val → IProp I B GF}

/-- The step functional of the weakest precondition preserves the families that fit at `b`. -/
theorem fits_wpPre (hw : Fits b (wsat S d)) (hS : NSet.Subset S (below b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v))
    (X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF) (hX : FitsConf b X) :
    FitsConf b (wpPre S d X) := by
  rintro ⟨E, e, Φ⟩ ⟨hE, hΦ⟩
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h]
    exact fits_fupd_of hw hE hE (hΦ v)
  | none =>
    rw [wpPre_of_toVal_none h]
    refine Fits.forall fun σ => (hσ σ).wand (fits_fupd_of hw hE (NSet.empty_subset _)
      ((fits_pure _ _).sep (Fits.forall fun obs => Fits.forall fun e₂ => Fits.forall fun σ₂ =>
        Fits.forall fun efs => (fits_pure _ _).wand (fits_fupd_of hw (NSet.empty_subset _) hE
          ((hσ σ₂).sep ((hX (E, e₂, Φ) ⟨hE, hΦ⟩).sep
            (Fits.bigSepL fun _ ef => hX (S, ef, forkPost) ⟨hS, hfork⟩)))))))

/-- A total weakest precondition whose domain, world satisfaction, program parameters, mask and
postcondition fit at `b` fits at `b`. -/
theorem fits_twp_of (hw : Fits b (wsat S d)) (hS : NSet.Subset S (below b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v))
    (hE : NSet.Subset E (below b)) (hΦ : ∀ v, Fits b (Φ v)) : Fits b (twp S d E e Φ) :=
  fits_lfp_of (ConfBelow b) wpPre_monotone (fits_wpPre hw hS hσ hfork) (a := (E, e, Φ)) ⟨hE, hΦ⟩

variable {J : CallSpec (IProp I B GF) (IName I) Expr Val}

/-- One step of the weakest precondition preserves the families that fit at `b`, if the
interface preserves fitting at `b`. -/
theorem fits_wpStep (hw : Fits b (wsat S d)) (hS : NSet.Subset S (below b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v)) (hJ : J.FitsAt b)
    (X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF) (hX : FitsConf b X) :
    FitsConf b (wpStep S d J X) := by
  rintro ⟨E, e, Φ⟩ ha
  exact fits_fupd_of hw ha.1 ha.1
    ((fits_wpPre hw hS hσ hfork X hX _ ha).or (fits_call hJ X hX _ ha))

/-- A weakest precondition at the empty hypothesis whose domain, world satisfaction, program
parameters, mask and postcondition fit at `b` fits at `b`, if the interface preserves fitting at
`b`: it is the greatest fixed point of its step (`pwp_eq_gfp`). -/
theorem fits_pwp_of (hw : Fits b (wsat S d)) (hS : NSet.Subset S (below b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v)) (hJ : J.FitsAt b)
    (hE : NSet.Subset E (below b)) (hΦ : ∀ v, Fits b (Φ v)) : Fits b (pwp S d J ⊥ E e Φ) := by
  have h : pwp S d J ⊥ E e Φ = Lattice.gfp (wpStep S d J) (E, e, Φ) :=
    congrFun pwp_eq_gfp (E, e, Φ)
  rw [h]
  exact fits_gfp_of (ConfBelow b) wpStep_monotone (fits_wpStep hw hS hσ hfork hJ)
    (a := (E, e, Φ)) ⟨hE, hΦ⟩

end WeakestPre

/-! ## Rank inference for weakest preconditions -/

/-- The program parameters (the state interpretation and the postcondition of forked threads)
fit at rank `s`, found by instance search. -/
class ProgramRank (I : Type u) [Rank I] (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (State Val : Type _)
    [ProgramG (IProp I B GF) State Val] (s : outParam I) : Prop where
  /-- The state interpretation fits at `s`. -/
  fits_stateInterp : ∀ σ : State, Fits s (stateInterp (PROP := IProp I B GF) σ)
  /-- The postcondition of forked threads fits at `s`. -/
  fits_forkPost : ∀ v : Val, Fits s (forkPost (PROP := IProp I B GF) v)

namespace HasRank

variable {d : Label I B GF U → IProp I B GF} {a r s t t' : I} {E : NSet (IName I)}
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val] {e : Expr} {Φ : Val → IProp I B GF}

variable {J : CallSpec (IProp I B GF) (IName I) Expr Val}

/-- A weakest precondition at the empty hypothesis over the names below `a`, at a decoder that fits
below `a`, with a mask below `a`, against an interface that preserves fitting at the rank found
(the empty interface: `CallSpec.FitsAt.empty`), has the rank of the maximum of `a`, the rank of the
program parameters and the rank of the postcondition. -/
instance pwp [DecBelow d a] [ProgramRank I B GF State Val s]
    [∀ v, HasRank (Φ v) r] [MaskBelow E a] [e₁ : RankEq (max s r) t']
    [e₂ : RankEq (max a t') t] [J.FitsAt t] :
    HasRank (NoStepIndex.pwp (below a) d J ⊥ E e Φ) t := by
  obtain ⟨rfl⟩ := e₁
  obtain ⟨rfl⟩ := e₂
  have ha : a ≤ max a (max s r) := Std.left_le_max
  have hs : s ≤ max a (max s r) := Std.le_trans Std.left_le_max Std.right_le_max
  have hr : r ≤ max a (max s r) := Std.le_trans Std.right_le_max Std.right_le_max
  exact ⟨fits_pwp_of (fits_wsat.mono ha) (below_mono ha)
    (fun σ => (ProgramRank.fits_stateInterp σ).mono hs)
    (fun v => (ProgramRank.fits_forkPost v).mono hs) ‹_›
    (MaskBelow.mono ha) (fun v => fits_of_le hr)⟩

/-- A total weakest precondition over the names below `a`, at a decoder that fits below `a`, with a
mask below `a`, has the rank of the maximum of `a`, the rank of the program parameters and the rank
of the postcondition. -/
instance twp [DecBelow d a] [ProgramRank I B GF State Val s] [∀ v, HasRank (Φ v) r]
    [MaskBelow E a] [e₁ : RankEq (max s r) t'] [e₂ : RankEq (max a t') t] :
    HasRank (NoStepIndex.twp (below a) d E e Φ) t := by
  obtain ⟨rfl⟩ := e₁
  obtain ⟨rfl⟩ := e₂
  have ha : a ≤ max a (max s r) := Std.left_le_max
  have hs : s ≤ max a (max s r) := Std.le_trans Std.left_le_max Std.right_le_max
  have hr : r ≤ max a (max s r) := Std.le_trans Std.right_le_max Std.right_le_max
  exact ⟨fits_twp_of (fits_wsat.mono ha) (below_mono ha)
    (fun σ => (ProgramRank.fits_stateInterp σ).mono hs)
    (fun v => (ProgramRank.fits_forkPost v).mono hs) (MaskBelow.mono ha)
    (fun v => fits_of_le hr)⟩

end HasRank

end

end NoStepIndex

end
