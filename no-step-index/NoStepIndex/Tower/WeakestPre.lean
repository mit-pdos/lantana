/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Tower.Cut
public import NoStepIndex.Tower.FitsFix
public import NoStepIndex.Program.WeakestPre

/-! # Weakest preconditions over a cut

The weakest preconditions of `NoStepIndex/Program/WeakestPre.lean` over the cut at `b` (the names
of rank below `b`, `NoStepIndex/Tower/Cut.lean`):

* reuse over a larger cut and over the whole domain `NSet.univ` (`wp_cut_mono`, `wp_cut_univ`,
  `twp_cut_mono`, `twp_cut_univ`), from `wp_mono_domain` and `twp_mono_domain`;
* weakest preconditions over the cut at `b` fit at `b` (`fits_wp`, `fits_twp`), by the
  fixed-point lemmas of `NoStepIndex/Tower/FitsFix.lean`, for a state interpretation and a
  postcondition of forked threads that fit at `b`;
* rank inference (`HasRank.wp`, `HasRank.twp`): the rank found is the maximum of `a`, of the rank
  of the program parameters (`ProgramRank`) and of the rank of the postcondition, provided the
  mask is below `a` (`MaskBelow`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u

section
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-! ## Reuse over a larger cut -/

section CutMono

variable {d : Label I B U → IProp I B U} {a b : I} {E : NSet (IName I)}
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val] {e : Expr} {Φ : Val → IProp I B U}

/-- A weakest precondition over a cut is one over any larger cut. -/
theorem wp_cut_mono (h : a ≤ b) : wp (cut a) d E e Φ ⊢ wp (cut b) d E e Φ :=
  wp_mono_domain (cut_mono h)

/-- A weakest precondition over a cut is one over the whole domain. -/
theorem wp_cut_univ : wp (cut a) d E e Φ ⊢ wp NSet.univ d E e Φ :=
  wp_mono_domain (cut_subset_univ a)

/-- A total weakest precondition over a cut is one over any larger cut. -/
theorem twp_cut_mono (h : a ≤ b) : twp (cut a) d E e Φ ⊢ twp (cut b) d E e Φ :=
  twp_mono_domain (cut_mono h)

/-- A total weakest precondition over a cut is one over the whole domain. -/
theorem twp_cut_univ : twp (cut a) d E e Φ ⊢ twp NSet.univ d E e Φ :=
  twp_mono_domain (cut_subset_univ a)

end CutMono

/-! ## Weakest preconditions -/

section WeakestPre

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]
variable {D : (r : I) → U (Carrier B U r) → IProp I B U} {b : I} {S E : NSet (IName I)}
  {d : Label I B U → IProp I B U}
  {e : Expr} {Φ : Val → IProp I B U}

/-- The step functional of the weakest precondition preserves fitting at `b` on the indices
with a mask below `b` and a postcondition that fits at `b`. -/
theorem fits_wpPre (hw : Fits b (wsat S d)) (hS : NSet.Subset S (cut b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (X : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U)
    (hX : ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a))
    (a : NSet (IName I) × Expr × (Val → IProp I B U))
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

/-- A weakest precondition whose domain, world satisfaction, program parameters, mask and
postcondition fit at `b` fits at `b`. -/
theorem fits_wp_of (hw : Fits b (wsat S d)) (hS : NSet.Subset S (cut b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) : Fits b (wp S d E e Φ) :=
  fits_gfp_of (fun a => NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) wpPre_mono
    (fits_wpPre hw hS hσ hfork) (a := (E, e, Φ)) ⟨hE, hΦ⟩

/-- A total weakest precondition whose domain, world satisfaction, program parameters, mask and
postcondition fit at `b` fits at `b`. -/
theorem fits_twp_of (hw : Fits b (wsat S d)) (hS : NSet.Subset S (cut b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) : Fits b (twp S d E e Φ) :=
  fits_lfp_of (fun a => NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) wpPre_mono
    (fits_wpPre hw hS hσ hfork) (a := (E, e, Φ)) ⟨hE, hΦ⟩

/-- A weakest precondition over the cut at `b`, with a mask below `b`, a postcondition that fits
at `b`, and program parameters that fit at `b`, fits at `b`. -/
theorem fits_wp [Stratified D]
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (wp (cut b) (dec D) E e Φ) :=
  fits_wp_of fits_wsat (NSet.Subset.refl _) hσ hfork hE hΦ

/-- A total weakest precondition over the cut at `b`, with a mask below `b`, a postcondition that
fits at `b`, and program parameters that fit at `b`, fits at `b`. -/
theorem fits_twp [Stratified D]
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (twp (cut b) (dec D) E e Φ) :=
  fits_twp_of fits_wsat (NSet.Subset.refl _) hσ hfork hE hΦ

end WeakestPre

/-! ## Rank inference for weakest preconditions -/

/-- The program parameters (the state interpretation and the postcondition of forked threads)
fit at rank `s`, found by instance search. -/
class ProgramRank (I : Type u) [Rank I] (B : Type u) [UCMRA B] (U : Type u → Type u)
    (State Val : Type _)
    [ProgramG (IProp I B U) State Val] (s : outParam I) : Prop where
  /-- The state interpretation fits at `s`. -/
  fits_stateInterp : ∀ σ : State, Fits s (stateInterp (PROP := IProp I B U) σ)
  /-- The postcondition of forked threads fits at `s`. -/
  fits_forkPost : ∀ v : Val, Fits s (forkPost (PROP := IProp I B U) v)

namespace HasRank

variable {D : (r : I) → U (Carrier B U r) → IProp I B U} {a r s t t' : I}
  {E : NSet (IName I)}

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val] {e : Expr} {Φ : Val → IProp I B U}

/-- The rank of a weakest precondition over the cut at `a`, as a fitting statement: the maximum
of `a`, the rank of the program parameters and the rank of the postcondition. -/
theorem fits_wp_max [Stratified D] [ProgramRank I B U State Val s] [∀ v, HasRank (Φ v) r]
    [MaskBelow E a] : Fits (Rank.max a (Rank.max s r)) (wp (cut a) (dec D) E e Φ) := by
  have ha := Rank.le_max_left a (Rank.max s r)
  have hs := Rank.le_trans (Rank.le_max_left s r) (Rank.le_max_right a (Rank.max s r))
  have hr := Rank.le_trans (Rank.le_max_right s r) (Rank.le_max_right a (Rank.max s r))
  exact fits_wp_of (fits_wsat_of (cut_mono ha)) (cut_mono ha)
    (fun σ => (ProgramRank.fits_stateInterp σ).mono hs)
    (fun v => (ProgramRank.fits_forkPost v).mono hs) (MaskBelow.mono ha)
    (fun v => fits_of_le hr)

/-- The rank of a total weakest precondition over the cut at `a`, as a fitting statement. -/
theorem fits_twp_max [Stratified D] [ProgramRank I B U State Val s] [∀ v, HasRank (Φ v) r]
    [MaskBelow E a] : Fits (Rank.max a (Rank.max s r)) (twp (cut a) (dec D) E e Φ) := by
  have ha := Rank.le_max_left a (Rank.max s r)
  have hs := Rank.le_trans (Rank.le_max_left s r) (Rank.le_max_right a (Rank.max s r))
  have hr := Rank.le_trans (Rank.le_max_right s r) (Rank.le_max_right a (Rank.max s r))
  exact fits_twp_of (fits_wsat_of (cut_mono ha)) (cut_mono ha)
    (fun σ => (ProgramRank.fits_stateInterp σ).mono hs)
    (fun v => (ProgramRank.fits_forkPost v).mono hs) (MaskBelow.mono ha)
    (fun v => fits_of_le hr)

/-- A weakest precondition over the cut at `a` with a mask below `a` has the rank of the maximum
of `a`, the rank of the program parameters and the rank of the postcondition. -/
instance wp [Stratified D] [ProgramRank I B U State Val s] [∀ v, HasRank (Φ v) r]
    [MaskBelow E a] [e₁ : RankEq (Rank.max s r) t'] [e₂ : RankEq (Rank.max a t') t] :
    HasRank (NoStepIndex.wp (cut a) (dec D) E e Φ) t :=
  ⟨e₂.eq ▸ e₁.eq ▸ fits_wp_max⟩

/-- A total weakest precondition over the cut at `a` with a mask below `a` has the rank of the
maximum of `a`, the rank of the program parameters and the rank of the postcondition. -/
instance twp [Stratified D] [ProgramRank I B U State Val s] [∀ v, HasRank (Φ v) r]
    [MaskBelow E a] [e₁ : RankEq (Rank.max s r) t'] [e₂ : RankEq (Rank.max a t') t] :
    HasRank (NoStepIndex.twp (cut a) (dec D) E e Φ) t :=
  ⟨e₂.eq ▸ e₁.eq ▸ fits_twp_max⟩

end HasRank

end

end NoStepIndex

end
