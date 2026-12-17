module

public import NoStepIndex.Model.InvTower.Below
public import NoStepIndex.Model.InvTower.FUpdLe
public import NoStepIndex.Model.Tower.FitsFix
public import NoStepIndex.ProgramLogic.WeakestPre.Simulation
public import NoStepIndex.ProgramLogic.WeakestPre.CallSpec
public import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre

/-! # Weakest preconditions over the names below a rank

The weakest preconditions of `ProgramLogic/WeakestPre/WeakestPre.lean` over the names below `b`
(`below b`, `Model/InvTower/Below.lean`) fit at `b`, so they can be stored in an invariant at `b` or
above. A call specification preserves fitting at `b` (`CallSpec.PreservesFits`) when, for a family
that fits, its calls at a configuration below `b` fit; the step functional and one step against such
a call specification preserve the families that fit. At the empty hypothesis `pwp` is the greatest
fixed point of its step and so fits (`fits_pwp`); at another hypothesis its closure quantifies
over intermediate postconditions, which need not fit. Rank inference (`HasRank`) gives a weakest
precondition the maximum of the rank of its domain, of the program parameters (`ProgramRank`) and of
its postcondition. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]

/-! ## Reuse over the names below a larger rank -/

section BelowMono

variable {d : Label I B GF U → IProp I B GF} {b b' : I}
variable [ProgramG (IProp I B GF) State Val] {E : NSet (IName I)} {e : Expr}
  {Φ : Val → IProp I B GF}
  {J : CallSpec (IProp I B GF) (IName I) Expr Val}
  {r g : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF}

theorem gwp_below_mono (h : b ≤ b') : gwp (below b) d J r g E e Φ ⊢ gwp (below b') d J r g E e Φ :=
  gwp_mono_domain (below_mono h)

end BelowMono

section pwpMonoBelow

variable [ProgramG (IProp I B GF) State Val]
variable {d : Label I B GF U → IProp I B GF} {J J' : CallSpec (IProp I B GF) (IName I) Expr Val}
  {g : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF} {b b' : I}
  {E E' : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B GF}

theorem pwp_mono_below (h : b ≤ b') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp (below b) d J ⊥ E e Φ ⊢ pwp (below b') d J' g E' e Φ :=
  pwp_mono_fupdLe (fupdLe_below h) hJ hE

end pwpMonoBelow

/-! ## Configurations below a rank -/

/-- The configuration `a` is below `b`: its mask lies below `b` and its postcondition fits at `b`.
-/
def ConfBelow (b : I) (a : NSet (IName I) × Expr × (Val → IProp I B GF)) : Prop :=
  NSet.Subset a.1 (below b) ∧ ∀ v, Fits b (a.2.2 v)

/-- The family `W` fits at `b` at every configuration below `b`. -/
def FitsConf (b : I) (W : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF) : Prop :=
  ∀ a, ConfBelow b a → Fits b (W a)

/-! ## Call specifications that preserve fitting -/

section preservesFits

variable {b : I}

/-- The call specification `J` preserves fitting at `b`: for a family that fits at `b`, a call at a
configuration below `b` fits at `b`. -/
class CallSpec.PreservesFits (J : CallSpec (IProp I B GF) (IName I) Expr Val) (b : I) : Prop where
  /-- The specification preserves fitting at `b`. -/
  fits : ∀ W : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF, FitsConf b W →
    ∀ E e Q, ConfBelow b (E, e, Q) → Fits b (J.spec W E e Q)

/-- The empty call specification preserves fitting at every rank. -/
instance CallSpec.PreservesFits.empty (b : I) :
    (∅ : CallSpec (IProp I B GF) (IName I) Expr Val).PreservesFits b where
  fits _ _ _ _ _ _ := fits_false b

/-- The union of two call specifications that preserve fitting at `b` preserves it. -/
instance CallSpec.PreservesFits.union {J J' : CallSpec (IProp I B GF) (IName I) Expr Val}
    [hJ : J.PreservesFits b] [hJ' : J'.PreservesFits b] : (J ∪ J').PreservesFits b where
  fits W hW E e Q ha := (hJ.fits W hW E e Q ha).or (hJ'.fits W hW E e Q ha)

theorem fits_call {J : CallSpec (IProp I B GF) (IName I) Expr Val} (hJ : J.PreservesFits b)
    (W : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF) (hW : FitsConf b W) :
    FitsConf b (J.call W) := by
  rintro ⟨E, e, Φ⟩ ha
  rw [CallSpec.call_eq]
  exact Fits.exists fun ctx => Fits.exists fun e' => (fits_pure _ _).sep
    (hJ.fits W hW E e' _ ⟨ha.1, fun v => hW _ ha⟩)

end preservesFits

/-! ## Weakest preconditions -/

section WeakestPre

variable [ProgramG (IProp I B GF) State Val]
variable {b : I} {S E : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {e : Expr}
  {Φ : Val → IProp I B GF}

theorem fits_wpPre (hw : Fits b (wsat S d)) (hS : NSet.Subset S (below b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v))
    (W : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF) (hW : FitsConf b W) :
    FitsConf b (wpPre S d W) := by
  rintro ⟨E, e, Φ⟩ ⟨hE, hΦ⟩
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h]
    exact fits_fupd_of_fits_wsat hw hE hE (hΦ v)
  | none =>
    rw [wpPre_of_toVal_none h]
    refine Fits.forall fun σ => (hσ σ).wand (fits_fupd_of_fits_wsat hw hE (NSet.empty_subset _)
      ((fits_pure _ _).sep (Fits.forall fun obs => Fits.forall fun e₂ => Fits.forall fun σ₂ =>
        Fits.forall fun efs => (fits_pure _ _).wand
          (fits_fupd_of_fits_wsat hw (NSet.empty_subset _) hE
            ((hσ σ₂).sep ((hW (E, e₂, Φ) ⟨hE, hΦ⟩).sep
              (Fits.bigSepL fun _ ef => hW (S, ef, forkPost) ⟨hS, hfork⟩)))))))

theorem fits_twp (hw : Fits b (wsat S d)) (hS : NSet.Subset S (below b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v))
    (hE : NSet.Subset E (below b)) (hΦ : ∀ v, Fits b (Φ v)) : Fits b (twp S d E e Φ) :=
  fits_lfp_on (ConfBelow b) wpPre_monotone (fits_wpPre hw hS hσ hfork) (a := (E, e, Φ)) ⟨hE, hΦ⟩

variable {J : CallSpec (IProp I B GF) (IName I) Expr Val}

theorem fits_wpStep (hw : Fits b (wsat S d)) (hS : NSet.Subset S (below b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v)) (hJ : J.PreservesFits b)
    (W : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF) (hW : FitsConf b W) :
    FitsConf b (wpStep S d J W) := by
  rintro ⟨E, e, Φ⟩ ha
  exact fits_fupd_of_fits_wsat hw ha.1 ha.1
    ((fits_wpPre hw hS hσ hfork W hW _ ha).or (fits_call hJ W hW _ ha))

/-- A weakest precondition at the empty hypothesis over the names below `b` fits at `b` when its
parts do: there it is the greatest fixed point of its step. -/
theorem fits_pwp (hw : Fits b (wsat S d)) (hS : NSet.Subset S (below b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v)) (hJ : J.PreservesFits b)
    (hE : NSet.Subset E (below b)) (hΦ : ∀ v, Fits b (Φ v)) : Fits b (pwp S d J ⊥ E e Φ) := by
  have h : pwp S d J ⊥ E e Φ = Lattice.gfp (wpStep S d J) (E, e, Φ) :=
    congrFun pwp_eq_gfp (E, e, Φ)
  rw [h]
  exact fits_gfp_on (ConfBelow b) wpStep_monotone (fits_wpStep hw hS hσ hfork hJ)
    (a := (E, e, Φ)) ⟨hE, hΦ⟩

end WeakestPre

/-! ## Rank inference for weakest preconditions -/

/-- The program parameters, the state interpretation and the postcondition of forked threads, fit at
rank `s`, found by instance search. -/
class ProgramRank (I : Type u) [Rank I] (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (State Val : Type _)
    [ProgramG (IProp I B GF) State Val] (s : outParam I) : Prop where
  /-- The state interpretation fits at `s`. -/
  fits_stateInterp : ∀ σ : State, Fits s (stateInterp (PROP := IProp I B GF) σ)
  /-- The postcondition of forked threads fits at `s`. -/
  fits_forkPost : ∀ v : Val, Fits s (forkPost (PROP := IProp I B GF) v)

namespace HasRank

variable {d : Label I B GF U → IProp I B GF} {b r s t t' : I} {E : NSet (IName I)}
variable [ProgramG (IProp I B GF) State Val] {e : Expr} {Φ : Val → IProp I B GF}

variable {J : CallSpec (IProp I B GF) (IName I) Expr Val}

/-- Rank inference for a weakest precondition at the empty hypothesis over the names below `b`,
against a call specification that preserves fitting at the rank found. -/
instance pwp [DecBelow d b] [ProgramRank I B GF State Val s]
    [∀ v, HasRank (Φ v) r] [MaskBelow E b] [e₁ : RankEq (max s r) t']
    [e₂ : RankEq (max b t') t] [J.PreservesFits t] :
    HasRank (NoStepIndex.pwp (below b) d J ⊥ E e Φ) t := by
  obtain ⟨rfl⟩ := e₁
  obtain ⟨rfl⟩ := e₂
  have hb : b ≤ max b (max s r) := Std.left_le_max
  have hs : s ≤ max b (max s r) := Std.le_trans Std.left_le_max Std.right_le_max
  have hr : r ≤ max b (max s r) := Std.le_trans Std.right_le_max Std.right_le_max
  exact ⟨fits_pwp (fits_wsat.mono hb) (below_mono hb)
    (fun σ => (ProgramRank.fits_stateInterp σ).mono hs)
    (fun v => (ProgramRank.fits_forkPost v).mono hs) ‹_›
    (MaskBelow.mono hb) (fun v => fits_of_le hr)⟩

/-- Rank inference for a total weakest precondition over the names below `b`. -/
instance twp [DecBelow d b] [ProgramRank I B GF State Val s] [∀ v, HasRank (Φ v) r]
    [MaskBelow E b] [e₁ : RankEq (max s r) t'] [e₂ : RankEq (max b t') t] :
    HasRank (NoStepIndex.twp (below b) d E e Φ) t := by
  obtain ⟨rfl⟩ := e₁
  obtain ⟨rfl⟩ := e₂
  have hb : b ≤ max b (max s r) := Std.left_le_max
  have hs : s ≤ max b (max s r) := Std.le_trans Std.left_le_max Std.right_le_max
  have hr : r ≤ max b (max s r) := Std.le_trans Std.right_le_max Std.right_le_max
  exact ⟨fits_twp (fits_wsat.mono hb) (below_mono hb)
    (fun σ => (ProgramRank.fits_stateInterp σ).mono hs)
    (fun v => (ProgramRank.fits_forkPost v).mono hs) (MaskBelow.mono hb)
    (fun v => fits_of_le hr)⟩

end HasRank

end NoStepIndex

end
