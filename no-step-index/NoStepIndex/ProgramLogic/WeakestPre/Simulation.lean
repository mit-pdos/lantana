module

public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre
public import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre
public import NoStepIndex.Model.Inv.FUpdLe

/-! # Simulation and joint monotonicity

Simulation of the weakest precondition along an adjunction that maps its closure into a closure
(`gwp_sim`). At the identity it gives, at once, the monotonicity of the weakest precondition in its
call specification, hypotheses and mask and along every bound and decoder whose masked updates
include its own (`FUpdLe`); so what is stated under a bound holds under every larger one
(`gwp_mono_bound`). Under a persistent proposition the call specification may change
(`gwp_mono_callSpec_persistent`), by simulation along `R ∗ ·`. See `docs/consistent-knowledge.md`
§2.3. -/

@[expose] public section

namespace NoStepIndex
open Iris BI BigSepL Iris.Std.LawfulSet
open Iris.ProgramLogic
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]

/-! ## Simulation

Along a map `ρ` into another complete lattice, such as the weakest precondition of another
language along a compiler. -/

section simulation

variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Expr Val}
variable {L₂ : Type _} [Lattice.CompleteLattice L₂] {F₂ clo₂ : L₂ → L₂}
  {ρ : (Conf B GF Expr Val → iProp B GF) → L₂} {ρ' : L₂ → Conf B GF Expr Val → iProp B GF}
  {r g : Conf B GF Expr Val → iProp B GF} {r₂ g₂ : L₂}

theorem gwp_sim (hF₂ : Lattice.Monotone F₂) (hclo₂ : Lattice.Monotone clo₂)
    (hρ : ∀ W y, ρ W ≤ y ↔ W ≤ ρ' y) (hclo : ∀ W, ρ (wpClo β d W) ≤ clo₂ (ρ W))
    (hstep : ∀ W, ρ (wpStep β d J W) ≤ Lattice.gpaco F₂ clo₂ r₂ (ρ W))
    (hr : ρ r ≤ Lattice.gpaco F₂ clo₂ r₂ g₂) (hg : ρ g ≤ g₂) :
    ρ (gwpConf β d J r g) ≤ Lattice.gpaco F₂ clo₂ r₂ g₂ :=
  Lattice.gpaco_sim wpStep_monotone hF₂ hclo₂ hρ hclo hstep hr hg

end simulation

/-! ## Joint monotonicity

Forked threads run at the full mask, the same under every bound, so the call specification needs no
condition. -/

section joint

variable {β β' : Bound Ordinal.{0}} {d d' : Label Ordinal.{0} B GF U → iProp B GF}
  {J J' : CallSpec B GF Expr Val}
  {r g r' g' : Conf B GF Expr Val → iProp B GF} {E E' : NSet Name} {e : Expr}
  {Φ Ψ : Val → iProp B GF}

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

theorem pwp_mono_fupdLe (hw : FUpdLe β d β' d') (hJ : J ≤ J') (hE : E ⊆ E') :
    pwp β d J ⊥ E e Φ ⊢ pwp β' d' J' g E' e Φ :=
  gwp_mono_fupdLe hw hJ (fun _ => .rfl) (fun _ => false_elim) hE

theorem pwp_wand_fupdLe (hw : FUpdLe β d β' d') (hJ : J ≤ J') (hE : E ⊆ E') :
    pwp β d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp β' d' J' g E' e Ψ :=
  pwp_wand.trans (pwp_mono_fupdLe hw hJ hE)

theorem twp_mono_fupdLe (hw : FUpdLe β d β' d') : twp β d E e Φ ⊢ twp β' d' E e Φ :=
  twp_ind (X := twpConf β' d') fun ⟨_, _, _⟩ =>
    (wpPre_mono_fupdLe hw.fupd_le subset_refl (fun _ _ => .rfl) fun _ _ => .rfl).trans
      (twp_unfold _).2

/-! ## Under a larger bound

At the same decoder; the larger bound is found by instance search (`BoundLe`). -/

theorem gwp_mono_bound [BoundLe β β'] : gwp β d J r g E e Φ ⊢ gwp β' d J r g E e Φ :=
  gwp_mono_fupdLe fupdLe_below (CallSpec.le_refl J) (fun _ => .rfl) (fun _ => .rfl) subset_refl

theorem pwp_mono_bound [BoundLe β β'] (hJ : J ≤ J') (hE : E ⊆ E') :
    pwp β d J ⊥ E e Φ ⊢ pwp β' d J' g E' e Φ :=
  pwp_mono_fupdLe fupdLe_below hJ hE

theorem twp_mono_bound [BoundLe β β'] : twp β d E e Φ ⊢ twp β' d E e Φ :=
  twp_mono_fupdLe fupdLe_below

end joint

/-! ## A persistent frame -/

section frame

variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Expr Val} {R : iProp B GF} [Persistent R] {W : Conf B GF Expr Val → iProp B GF}
  {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

theorem wpPre_sep_persistent :
    R ∗ wpPre β d W (E, e, Φ) ⊢ wpPre β d (fun a => iprop(R ∗ W a)) (E, e, Φ) := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact sep_elim_right
  | none =>
    have hfork : ∀ efs : List Expr, R ∗ ([∗list] ef ∈ efs, W (⊤, ef, forkPost)) ⊢
        [∗list] ef ∈ efs, iprop(R ∗ W (⊤, ef, forkPost)) := fun _ =>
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

omit [ProgramG B GF State Val] in
theorem wpClo_sep_persistent (a : Conf B GF Expr Val) :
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

theorem gwp_mono_callSpec_persistent {J' : CallSpec B GF Expr Val}
    {r g : Conf B GF Expr Val → iProp B GF}
    (h : ∀ W E e Q, R ∗ J.spec W E e Q ⊢ J'.spec (fun a => iprop(R ∗ W a)) E e Q) :
    R ∗ gwp β d J r g E e Φ ⊢ gwp β d J' r g E e Φ := by
  have hρ : ∀ W W' : Conf B GF Expr Val → iProp B GF,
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
