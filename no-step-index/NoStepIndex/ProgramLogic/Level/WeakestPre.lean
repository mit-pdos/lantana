import NoStepIndex.Model.InvTower.Cut
import NoStepIndex.Model.InvTower.WorldOrder
import NoStepIndex.Model.Tower.FitsFix
import NoStepIndex.ProgramLogic.Judgment.World
import NoStepIndex.ProgramLogic.Judgment.CallSpec
import NoStepIndex.ProgramLogic.Judgment.Total.Judgment

/-! # Weakest preconditions over a cut

The weakest preconditions of `ProgramLogic/Judgment/Judgment.lean` over the cut at `b` (the names
of rank below `b`, `Model/InvTower/Cut.lean`), at a decoder of the tower. This file builds on the
model side of the cut (world satisfaction and masked updates over a cut fit at the cut,
`fits_wsat`, `fits_fupd`; masks below a rank, `MaskBelow`; rank inference for masked updates,
`HasRank.fupd`) and on the fixed-point lemmas of `Model/Tower/FitsFix.lean`:

* reuse over a larger cut and over the whole domain `NSet.univ` (`gwp_cut_mono`, `gwp_cut_univ`,
  `twp_cut_mono`, `twp_cut_univ`), from `gwp_mono_domain` and `twp_mono_domain`
  (`ProgramLogic/Judgment/World.lean`, `ProgramLogic/Judgment/Total/Judgment.lean`); and over a
  larger cut, against a larger interface, at a larger mask and at any hypothesis
  (`pwp_weaken_cut`), from the extensions of worlds of the tower
  (`Model/InvTower/WorldOrder.lean`);
* weakest preconditions over the cut at `b` fit at `b` (`fits_pwp_bot`, `fits_twp`), for a state
  interpretation and a postcondition of forked threads that fit at `b` and, for `pwp`, at the
  empty hypothesis, against a composable interface that preserves fitting at `b`. There `pwp` is
  the greatest fixed point of its step (`pwp_eq_gfp`); at another hypothesis it is not (its
  closure quantifies over intermediate postconditions, which need not fit). The class
  `Iface.FitsAt J b` says that `J` is composable and preserves fitting at `b`; it holds of the
  empty interface and of unions (`Iface.FitsAt.empty`, `Iface.FitsAt.union`), and then the
  weakest precondition fits (`fits_pwp_iface`). The interface of a call specification preserves
  fitting when the specification does (`fits_callSpec_iface`);
* rank inference (`HasRank`, `Model/Tower/HasRank.lean`) for weakest preconditions over a
  cut `cut a`: the rank found is the maximum of `a`, of the rank of the program parameters
  (`ProgramRank`) and of the rank of the postcondition, provided the mask is below `a`
  (`MaskBelow`) and, for `pwp`, the interface preserves fitting at the rank found
  (`HasRank.pwp_iface`, `HasRank.twp`).

So a weakest precondition over a cut can be stored in an invariant at that cut or above. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## Reuse over a larger cut -/

section CutMono

variable {d : Label I B GF U → IProp I B GF} {a b : I}
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val] {E : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B GF}
  {J : Iface (IProp I B GF) (IName I) Expr Val}
  {r g : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF}

/-- A weakest precondition over a cut is one over any larger cut, at all hypotheses. -/
theorem gwp_cut_mono (h : a ≤ b) : gwp (cut a) d J r g E e Φ ⊢ gwp (cut b) d J r g E e Φ :=
  gwp_mono_domain (cut_mono h)

/-- A weakest precondition over a cut is one over the whole domain, at all hypotheses. -/
theorem gwp_cut_univ : gwp (cut a) d J r g E e Φ ⊢ gwp NSet.univ d J r g E e Φ :=
  gwp_mono_domain (cut_subset_univ a)

/-- A total weakest precondition over a cut is one over any larger cut. -/
theorem twp_cut_mono (h : a ≤ b) : twp (cut a) d E e Φ ⊢ twp (cut b) d E e Φ :=
  twp_mono_domain (cut_mono h)

/-- A total weakest precondition over a cut is one over the whole domain. -/
theorem twp_cut_univ : twp (cut a) d E e Φ ⊢ twp NSet.univ d E e Φ :=
  twp_mono_domain (cut_subset_univ a)

end CutMono

section weaken

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {d : Label I B GF U → IProp I B GF} {J J' : Iface (IProp I B GF) (IName I) Expr Val}
  {X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF} {b b' : I}
  {E E' : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B GF}

/-- A weakest precondition over a cut is one over any larger cut, against any larger interface,
at any larger mask and at any hypothesis. -/
theorem pwp_weaken_cut (h : b ≤ b') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp (cut b) d J ⊥ E e Φ ⊢ pwp (cut b') d J' X E' e Φ :=
  pwp_weaken (subWorld_cut h) hJ hE

end weaken

/-! ## Weakest preconditions -/

section WeakestPre

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {D : (r : I) → U (Carrier B GF r) → IProp I B GF} {b : I} {S E : NSet (IName I)}
  {d : Label I B GF U → IProp I B GF}
  {e : Expr} {Φ : Val → IProp I B GF}

/-- The step functional of the weakest precondition preserves fitting at `b` on the indices
with a mask below `b` and a postcondition that fits at `b`. -/
theorem fits_wpPre (hw : Fits b (wsat S d)) (hS : NSet.Subset S (cut b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v))
    (X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF)
    (hX : ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a))
    (a : NSet (IName I) × Expr × (Val → IProp I B GF))
    (ha : NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) : Fits b (wpPre S d X a) := by
  obtain ⟨E, e, Φ⟩ := a
  obtain ⟨hE, hΦ⟩ := ha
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
theorem fits_twp_of (hw : Fits b (wsat S d)) (hS : NSet.Subset S (cut b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) : Fits b (twp S d E e Φ) :=
  fits_lfp_of (fun a => NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) wpPre_mono
    (fits_wpPre hw hS hσ hfork) (a := (E, e, Φ)) ⟨hE, hΦ⟩

/-- A total weakest precondition over the cut at `b`, with a mask below `b`, a postcondition that
fits at `b`, and program parameters that fit at `b`, fits at `b`. -/
theorem fits_twp [Stratified D]
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (twp (cut b) (dec D) E e Φ) :=
  fits_twp_of fits_wsat (NSet.Subset.refl _) hσ hfork hE hΦ

variable {J : Iface (IProp I B GF) (IName I) Expr Val}
  {X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF}

/-- One step of the weakest precondition preserves fitting at `b` on the indices with a mask
below `b` and a postcondition that fits at `b`, if the interface does. -/
theorem fits_wpStep (hw : Fits b (wsat S d)) (hS : NSet.Subset S (cut b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v))
    (hJ : ∀ X, (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (J X a))
    (X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF)
    (hX : ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a))
    (a : NSet (IName I) × Expr × (Val → IProp I B GF))
    (ha : NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) : Fits b (wpStep S d J X a) := by
  obtain ⟨E, e, Φ⟩ := a
  exact fits_fupd_of hw ha.1 ha.1 ((fits_wpPre hw hS hσ hfork X hX _ ha).or (hJ X hX _ ha))

/-- A weakest precondition at the empty hypothesis, against a composable interface, whose
domain, world satisfaction, program parameters, mask and postcondition fit at `b` fits at `b`, if
the interface preserves fitting at `b`: it is the greatest fixed point of its step
(`pwp_eq_gfp`). -/
theorem fits_pwp_of [J.Composable] (hw : Fits b (wsat S d)) (hS : NSet.Subset S (cut b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v))
    (hJ : ∀ X, (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (J X a))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) : Fits b (pwp S d J ⊥ E e Φ) := by
  have h : pwp S d J ⊥ E e Φ = gfp (wpStep S d J) (E, e, Φ) := congrFun pwp_eq_gfp (E, e, Φ)
  rw [h]
  exact fits_gfp_of (fun a => NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) wpStep_mono
    (fun W hW => fits_wpStep hw hS hσ hfork hJ W hW) (a := (E, e, Φ)) ⟨hE, hΦ⟩

/-- A weakest precondition at the empty hypothesis over the cut at `b`, against a composable
interface that preserves fitting at `b`, with a mask below `b`, a postcondition that fits at `b`
and program parameters that fit at `b`, fits at `b`: it can be stored in an invariant of rank
`b`. -/
theorem fits_pwp_bot [Stratified D] [J.Composable]
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v))
    (hJ : ∀ X, (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (J X a))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (pwp (cut b) (dec D) J ⊥ E e Φ) :=
  fits_pwp_of fits_wsat (NSet.Subset.refl _) hσ hfork hJ hE hΦ

omit [ProgramG (IProp I B GF) State Val] in
/-- The interface of a call specification preserves fitting at `b` if the specification
does: for a family that fits at `b`, a mask below `b` and a postcondition that fits at `b`. -/
theorem fits_callSpec_iface (C : CallSpec (IProp I B GF) (IName I) Expr Val)
    (hC : ∀ X, (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ E e Q, NSet.Subset E (cut b) → (∀ v, Fits b (Q v)) → Fits b (C.spec X E e Q))
    (X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF)
    (hX : ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a))
    (a : NSet (IName I) × Expr × (Val → IProp I B GF))
    (ha : NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) : Fits b (C.iface X a) := by
  obtain ⟨E, e, Φ⟩ := a
  rw [CallSpec.iface_eq]
  exact Fits.exists fun ctx => Fits.exists fun e' => (fits_pure _ _).sep
    (hC X hX E e' _ ha.1 fun v => hX _ ⟨ha.1, ha.2⟩)

end WeakestPre

/-! ## Interfaces that preserve fitting -/

section fitsAt

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
variable {b : I}

/-- The interface `J` is composable and preserves fitting at `b`: for a family of continuations
that fits at `b` on the configurations with a mask below `b` and a postcondition that fits at `b`,
the operations of `J` at such a configuration fit at `b`. This is the hypothesis on the interface
of `fits_pwp_bot` (composability makes the weakest precondition at the empty hypothesis the
greatest fixed point of its step). -/
class Iface.FitsAt (J : Iface (IProp I B GF) (IName I) Expr Val) (b : I) : Prop
    extends Iface.Composable (State := State) (Obs := Obs) J where
  /-- The interface preserves fitting at `b`. -/
  fits : ∀ X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF,
    (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (J X a)

variable {J₁ J₂ : Iface (IProp I B GF) (IName I) Expr Val}

/-- The empty interface preserves fitting at every rank. -/
instance Iface.FitsAt.empty (b : I) :
    (∅ : Iface (IProp I B GF) (IName I) Expr Val).FitsAt (State := State) (Obs := Obs) b where
  fits _ _ _ _ := fits_false b

/-- The union of two interfaces that preserve fitting at `b` preserves fitting at `b`. -/
instance Iface.FitsAt.union [h₁ : J₁.FitsAt (State := State) (Obs := Obs) b]
    [h₂ : J₂.FitsAt (State := State) (Obs := Obs) b] :
    (J₁ ∪ J₂).FitsAt (State := State) (Obs := Obs) b where
  fits X hX a ha := (h₁.fits X hX a ha).or (h₂.fits X hX a ha)

end fitsAt

section fitsPwp

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {D : (r : I) → U (Carrier B GF r) → IProp I B GF}
  {J : Iface (IProp I B GF) (IName I) Expr Val} {b : I} {E : NSet (IName I)}
  {e : Expr} {Φ : Val → IProp I B GF}

/-- A weakest precondition at the empty hypothesis over the cut at `b`, against a composable
interface that preserves fitting at `b`, with a mask below `b`, a postcondition that fits at `b`
and program parameters that fit at `b`, fits at `b`. -/
theorem fits_pwp_iface [Stratified D] [J.FitsAt b]
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (pwp (cut b) (dec D) J ⊥ E e Φ) :=
  fits_pwp_bot hσ hfork (Iface.FitsAt.fits State Obs) hE hΦ

end fitsPwp

/-! ## Rank inference for weakest preconditions -/

/-- The program parameters (the state interpretation and the postcondition of forked threads)
fit at rank `s`, found by instance search. -/
class ProgramRank (I : Type u) [Rank I] (B : Type v) [UCMRA B] (GF : Type (max u v) → Type (max u v))
    [∀ X, UCMRA (GF X)]
    (State Val : Type _)
    [ProgramG (IProp I B GF) State Val] (s : outParam I) : Prop where
  /-- The state interpretation fits at `s`. -/
  fits_stateInterp : ∀ σ : State, Fits s (stateInterp (PROP := IProp I B GF) σ)
  /-- The postcondition of forked threads fits at `s`. -/
  fits_forkPost : ∀ v : Val, Fits s (forkPost (PROP := IProp I B GF) v)

namespace HasRank

variable {D : (r : I) → U (Carrier B GF r) → IProp I B GF} {a r s t t' : I} {E : NSet (IName I)}
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val] {e : Expr} {Φ : Val → IProp I B GF}

variable {J : Iface (IProp I B GF) (IName I) Expr Val}

/-- The rank of a weakest precondition at the empty hypothesis over the cut at `a`, against an
interface that preserves fitting at the rank found, as a fitting statement: the maximum of `a`,
the rank of the program parameters and the rank of the postcondition. -/
theorem fits_pwp_iface_max [Stratified D] [ProgramRank I B GF State Val s]
    [∀ v, HasRank (Φ v) r] [MaskBelow E a] [J.FitsAt (Rank.max a (Rank.max s r))] :
    Fits (Rank.max a (Rank.max s r)) (NoStepIndex.pwp (cut a) (dec D) J ⊥ E e Φ) := by
  have ha := Rank.le_max_left a (Rank.max s r)
  have hs := Rank.le_trans (Rank.le_max_left s r) (Rank.le_max_right a (Rank.max s r))
  have hr := Rank.le_trans (Rank.le_max_right s r) (Rank.le_max_right a (Rank.max s r))
  exact fits_pwp_of (fits_wsat_of (cut_mono ha)) (cut_mono ha)
    (fun σ => (ProgramRank.fits_stateInterp σ).mono hs)
    (fun v => (ProgramRank.fits_forkPost v).mono hs) (Iface.FitsAt.fits State Obs)
    (MaskBelow.mono ha) (fun v => fits_of_le hr)

/-- A weakest precondition at the empty hypothesis over the cut at `a` with a mask below `a`,
against an interface that preserves fitting at the rank found (the empty interface:
`Iface.FitsAt.empty`), has the rank of the maximum of `a`, the rank of the program parameters and
the rank of the postcondition. -/
instance pwp_iface [Stratified D] [ProgramRank I B GF State Val s]
    [∀ v, HasRank (Φ v) r] [MaskBelow E a] [e₁ : RankEq (Rank.max s r) t']
    [e₂ : RankEq (Rank.max a t') t] [J.FitsAt t] :
    HasRank (NoStepIndex.pwp (cut a) (dec D) J ⊥ E e Φ) t := by
  obtain ⟨h₁⟩ := e₁
  obtain ⟨h₂⟩ := e₂
  subst h₁ h₂
  exact ⟨fits_pwp_iface_max⟩

/-- The rank of a total weakest precondition over the cut at `a`, as a fitting statement. -/
theorem fits_twp_max [Stratified D] [ProgramRank I B GF State Val s] [∀ v, HasRank (Φ v) r]
    [MaskBelow E a] : Fits (Rank.max a (Rank.max s r)) (twp (cut a) (dec D) E e Φ) := by
  have ha := Rank.le_max_left a (Rank.max s r)
  have hs := Rank.le_trans (Rank.le_max_left s r) (Rank.le_max_right a (Rank.max s r))
  have hr := Rank.le_trans (Rank.le_max_right s r) (Rank.le_max_right a (Rank.max s r))
  exact fits_twp_of (fits_wsat_of (cut_mono ha)) (cut_mono ha)
    (fun σ => (ProgramRank.fits_stateInterp σ).mono hs)
    (fun v => (ProgramRank.fits_forkPost v).mono hs) (MaskBelow.mono ha)
    (fun v => fits_of_le hr)

/-- A total weakest precondition over the cut at `a` with a mask below `a` has the rank of the
maximum of `a`, the rank of the program parameters and the rank of the postcondition. -/
instance twp [Stratified D] [ProgramRank I B GF State Val s] [∀ v, HasRank (Φ v) r]
    [MaskBelow E a] [e₁ : RankEq (Rank.max s r) t'] [e₂ : RankEq (Rank.max a t') t] :
    HasRank (NoStepIndex.twp (cut a) (dec D) E e Φ) t :=
  ⟨e₂.eq ▸ e₁.eq ▸ fits_twp_max⟩

end HasRank

end

end NoStepIndex

end
