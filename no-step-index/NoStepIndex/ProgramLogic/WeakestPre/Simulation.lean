module

public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre
public import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre
public import NoStepIndex.Model.Inv.FUpdLe

/-! # Simulation and joint monotonicity

Simulation: the image of the weakest precondition along a map into another complete lattice, with a
right adjoint and mapping the closure into a closure there, is below a `gpaco` there when the image
of one step is (`Lattice.gpaco_sim`). At the identity it gives the monotonicity of the weakest
precondition in its call specification, hypotheses and mask and along every bound and decoder
`(β', d')` whose masked updates include those under `β` at `d` (`FUpdLe`, `Model/Inv/FUpdLe.lean`),
at once. Its case at a larger bound and the same decoder is how a weakest precondition stated under
a bound is used under every larger one (`gwp_mono_bound`, `pwp_mono_bound`): a specification under
`.rank 3` runs under `⊤`. The total weakest precondition is monotone in the same way, by induction
(`twp_mono_fupdLe`, `twp_mono_bound`). Under a persistent proposition the call specification may
change (`gwp_mono_callSpec_persistent`), by simulation along `R ∗ ·`; linking frames the handles of
a library so (`ProgramLogic/WeakestPre/Link.lean`). See `docs/consistent-knowledge.md` §2.3. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode BigSepL Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]

/-! ## Simulation

The weakest precondition along a map `ρ` of families of configurations into another complete
lattice, for instance the weakest precondition of another language along a compiler. -/

section simulation

variable {β : Bound I} {d : Label I B GF U → IProp I B GF} {J : CallSpec (IProp I B GF) Expr Val}
variable {L₂ : Type _} [Lattice.CompleteLattice L₂] {F₂ clo₂ : L₂ → L₂}
  {ρ : (Conf (IProp I B GF) Expr Val → IProp I B GF) → L₂}
  {ρ' : L₂ → Conf (IProp I B GF) Expr Val → IProp I B GF}
  {r g : Conf (IProp I B GF) Expr Val → IProp I B GF} {r₂ g₂ : L₂}

/-- Simulation: along an adjunction `ρ W ≤ y ↔ W ≤ ρ' y` whose left adjoint maps the closure into
`clo₂` (`hclo`) and one step into `gpaco F₂ clo₂ r₂ (ρ W)` (`hstep`), the image of `gwp β d J r g`
is below `gpaco F₂ clo₂ r₂ g₂` when the image of `r` is (`hr`) and that of `g` is below `g₂` (`hg`).
-/
theorem gwp_sim (hF₂ : Lattice.Monotone F₂) (hclo₂ : Lattice.Monotone clo₂)
    (hρ : ∀ W y, ρ W ≤ y ↔ W ≤ ρ' y) (hclo : ∀ W, ρ (wpClo β d W) ≤ clo₂ (ρ W))
    (hstep : ∀ W, ρ (wpStep β d J W) ≤ Lattice.gpaco F₂ clo₂ r₂ (ρ W))
    (hr : ρ r ≤ Lattice.gpaco F₂ clo₂ r₂ g₂) (hg : ρ g ≤ g₂) :
    ρ (gwpConf β d J r g) ≤ Lattice.gpaco F₂ clo₂ r₂ g₂ :=
  Lattice.gpaco_sim wpStep_monotone hF₂ hclo₂ hρ hclo hstep hr hg

end simulation

/-! ## Joint monotonicity

Along a larger bound and another decoder (`FUpdLe`). Forked threads run at the full mask, which is
the same under every bound, so no condition on the call specification is needed. -/

section joint

variable {β β' : Bound I} {d d' : Label I B GF U → IProp I B GF}
  {J J' : CallSpec (IProp I B GF) Expr Val}
  {r g r' g' : Conf (IProp I B GF) Expr Val → IProp I B GF} {E E' : NSet Name} {e : Expr}
  {Φ Ψ : Val → IProp I B GF}

/-- Joint monotonicity: to a bound and a decoder whose masked updates include those under `β` at
`d` (`hw`), a larger call specification (`hJ`), larger hypotheses (`hr`, `hg`) and a larger
mask. -/
theorem gwp_mono_fupdLe (hw : FUpdLe β d β' d') (hJ : J ≤ J') (hr : ∀ a, r a ⊢ r' a)
    (hg : ∀ a, g a ⊢ g' a) (hE : E ⊆ E') :
    gwp β d J r g E e Φ ⊢ gwp β' d' J' r' g' E' e Φ := by
  refine Entails.trans ?_ (gwp_mask_mono hE)
  refine Lattice.gpaco_le_gpaco (F₂ := wpStep β' d' J') (clo₂ := wpClo β' d') (r₂ := r') (g₂ := g')
    wpStep_monotone wpStep_monotone wpClo_monotone (fun W => wpClo_mono_fupdLe (W := W) hw.fupd_le)
    ?_ (fun a => (hr a).trans (Lattice.gpaco_base (r := r') a)) hg (E, e, Φ)
  rintro W ⟨E₀, e₀, Φ₀⟩
  refine ((hw.fupd_le _ _ _).trans (fupd_mono (or_mono ?_ ?_))).trans
    (Lattice.gpaco_step wpStep_monotone (E₀, e₀, Φ₀))
  · exact wpPre_mono_fupdLe hw.fupd_le subset_refl (fun _ _ => le_gupaco_apply _)
      fun _ _ => le_gupaco_apply _
  · exact (CallSpec.call_le hJ _).trans (J'.call_monotone (fun a => le_gupaco_apply a) _)

/-- A weakest precondition at the empty hypothesis under `β` at `d` holds under every `β'` at every
`d'` whose masked updates include those under `β` at `d`, against every larger call specification,
at every larger mask and at every hypothesis. -/
theorem pwp_mono_fupdLe (hw : FUpdLe β d β' d') (hJ : J ≤ J') (hE : E ⊆ E') :
    pwp β d J ⊥ E e Φ ⊢ pwp β' d' J' g E' e Φ :=
  gwp_mono_fupdLe hw hJ (fun _ => .rfl) (fun _ => false_elim) hE

theorem pwp_wand_fupdLe (hw : FUpdLe β d β' d') (hJ : J ≤ J') (hE : E ⊆ E') :
    pwp β d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp β' d' J' g E' e Ψ :=
  pwp_wand.trans (pwp_mono_fupdLe hw hJ hE)

/-- A total weakest precondition under `β` at `d` holds under every `β'` at every `d'` whose masked
updates include those under `β` at `d`: by induction, the step functional under `β` at `d` is one
under `β'` at `d'`. -/
theorem twp_mono_fupdLe (hw : FUpdLe β d β' d') : twp β d E e Φ ⊢ twp β' d' E e Φ :=
  twp_ind (X := twpConf β' d') fun ⟨_, _, _⟩ =>
    (wpPre_mono_fupdLe hw.fupd_le subset_refl (fun _ _ => .rfl) fun _ _ => .rfl).trans
      (twp_unfold _).2

/-! ## Under a larger bound

What is stated under a bound holds under every larger bound (`BoundLe`, found by instance search),
at the same decoder: the world satisfaction of the cells under the larger bound and not under the
smaller one is framed (`fupdLe_below`, `Model/Inv/FUpdLe.lean`). -/

/-- A weakest precondition under a bound is one under every larger bound, at the same call
specification, hypotheses and mask. -/
theorem gwp_mono_bound [BoundLe β β'] : gwp β d J r g E e Φ ⊢ gwp β' d J r g E e Φ :=
  gwp_mono_fupdLe fupdLe_below (CallSpec.le_refl J) (fun _ => .rfl) (fun _ => .rfl) subset_refl

/-- A weakest precondition at the empty hypothesis under a bound is one under every larger bound,
against every larger call specification, at every larger mask and at every hypothesis. -/
theorem pwp_mono_bound [BoundLe β β'] (hJ : J ≤ J') (hE : E ⊆ E') :
    pwp β d J ⊥ E e Φ ⊢ pwp β' d J' g E' e Φ :=
  pwp_mono_fupdLe fupdLe_below hJ hE

/-- A total weakest precondition under a bound is one under every larger bound, at the same
mask. -/
theorem twp_mono_bound [BoundLe β β'] : twp β d E e Φ ⊢ twp β' d E e Φ :=
  twp_mono_fupdLe fupdLe_below

end joint

/-! ## A persistent frame

A persistent proposition is carried into the reduct, the forked threads, the closure and the
calls, so that under it the call specification may change (`gwp_sim` along `R ∗ ·`). -/

section frame

variable {β : Bound I} {d : Label I B GF U → IProp I B GF} {J : CallSpec (IProp I B GF) Expr Val}
  {R : IProp I B GF} [Persistent R] {W : Conf (IProp I B GF) Expr Val → IProp I B GF}
  {E : NSet Name} {e : Expr} {Φ : Val → IProp I B GF}

/-- A persistent proposition enters the reduct and every forked thread of a step of the
program. -/
theorem wpPre_sep_persistent :
    R ∗ wpPre β d W (E, e, Φ) ⊢ wpPre β d (fun a => iprop(R ∗ W a)) (E, e, Φ) := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact sep_elim_right
  | none =>
    have hfork : ∀ efs : List Expr, R ∗ ([∗list] ef ∈ efs, W (NSet.univ, ef, forkPost)) ⊢
        [∗list] ef ∈ efs, iprop(R ∗ W (NSet.univ, ef, forkPost)) := fun _ =>
      (sep_mono_left (intuitionistically_of_intuitionistic.2.trans
        (bigSepL_intro fun _ _ _ => intuitionistically_elim))).trans bigSepL_sep_eqv.2
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h]
    iintro ⟨#HR, H⟩ %σ HSI
    imod H $$ HSI with ⟨%hred, H⟩
    imodintro
    iframe %hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, H, Hefs⟩
    imodintro
    iframe HSI HR H
    iapply hfork
    iframe HR Hefs

omit [ProgramG (IProp I B GF) State Val] in
/-- A persistent proposition enters the closure of the weakest precondition. -/
theorem wpClo_sep_persistent (a : Conf (IProp I B GF) Expr Val) :
    R ∗ wpClo β d W a ⊢ wpClo β d (fun a => iprop(R ∗ W a)) a := by
  obtain ⟨E, e, Φ⟩ := a
  refine sep_or_left.1.trans (or_mono ?_ (sep_or_left.1.trans (or_mono ?_ fupd_frame_left)))
  · simp only [bindClo_eq]
    iintro ⟨#HR, %ctx, %e₀, %Ψ, %h, H, HK⟩
    iexists ctx, e₀, Ψ
    iframe %h HR H
    iintro %v HΨ
    iapply HK $$ HΨ
  · simp only [weakenClo_eq]
    iintro ⟨#HR, %E', %Ψ, %h, H, HK⟩
    iexists E', Ψ
    iframe %h HR H HK

/-- Monotonicity in the call specification under a persistent proposition: if, with `R`, every
call that satisfies `J` satisfies `J'` with `R` added to the weakest preconditions it mentions
(`h`), then `R` and a weakest precondition against `J` give one against `J'`, at the same
hypotheses. -/
theorem gwp_mono_callSpec_persistent {J' : CallSpec (IProp I B GF) Expr Val}
    {r g : Conf (IProp I B GF) Expr Val → IProp I B GF}
    (h : ∀ W E e Q, R ∗ J.spec W E e Q ⊢ J'.spec (fun a => iprop(R ∗ W a)) E e Q) :
    R ∗ gwp β d J r g E e Φ ⊢ gwp β d J' r g E e Φ := by
  have hρ : ∀ W W' : Conf (IProp I B GF) Expr Val → IProp I B GF,
      (fun a => iprop(R ∗ W a)) ≤ W' ↔ W ≤ fun a => iprop(R -∗ W' a) := fun W W' => by
    rw [Lattice.pi_le_iff_entails, Lattice.pi_le_iff_entails]
    exact ⟨fun h a => wand_intro (sep_comm.1.trans (h a)), fun h a => wand_elim_swap (h a)⟩
  refine Lattice.pi_le_iff_entails.1 (gwp_sim (ρ := fun W a => iprop(R ∗ W a))
    (ρ' := fun W' a => iprop(R -∗ W' a)) (F₂ := wpStep β d J') (clo₂ := wpClo β d) (r₂ := r)
    (g₂ := g) wpStep_monotone wpClo_monotone hρ ?_ ?_ ?_ ?_) (E, e, Φ)
  · exact fun W => Lattice.pi_le_iff_entails.2 (wpClo_sep_persistent (W := W))
  · intro W
    refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
    have hW : ∀ a, iprop(R ∗ W a) ⊢
        gwpConf β d J' (fun a => iprop(R ∗ W a)) (fun a => iprop(R ∗ W a)) a := fun ⟨_, _, _⟩ =>
      gwp_base (r := fun a => iprop(R ∗ W a))
    refine (sep_mono_right wpStep_elim).trans (Entails.trans ?_ gwp_step)
    refine fupd_frame_left.trans (fupd_mono (sep_or_left.1.trans (or_mono ?_ ?_)))
    · exact wpPre_sep_persistent.trans (wpPre_monotone hW _)
    · rw [CallSpec.call_eq, CallSpec.call_eq]
      iintro ⟨#HR, %ctx, %e', %hctx, H⟩
      iexists ctx, e'
      iframe %hctx
      iapply J'.mono hW
      iapply J'.wand
      isplitl [H]
      · iapply h
        iframe HR H
      · iintro %v Hv
        iapply hW
        iframe HR Hv
  · exact Lattice.pi_le_iff_entails.2 fun ⟨_, _, _⟩ => sep_elim_right.trans gwp_base
  · exact Lattice.pi_le_iff_entails.2 fun _ => sep_elim_right

end frame

end NoStepIndex

end
