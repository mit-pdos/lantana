import NoStepIndex.Core.Program.Judgment
import NoStepIndex.Core.Fixpoint.Simulation
import NoStepIndex.Core.Inv.WorldOrder

/-! # Simulation and monotonicity in the world

Simulation (`gwp_sim`, `pwp_bot_sim`): for a map into any complete lattice that is a left adjoint
and maps the closure into the closure of the target, the image of the weakest precondition is
below the target when the image of one step is. Both hold against every interface. The
corollaries here:

* joint monotonicity in the domain, the decoder, the interface, the hypotheses and the mask
  (`gwp_mono_world`, `pwp_mono_world`, `gwp_mono_domain`, `pwp_mono_domain`, `pwp_lift_domain`),
  and its forms for the extensions of worlds (`SubWorld`, `NoStepIndex/Core/Inv/WorldOrder.lean`):
  to every larger world, interface, mask and hypothesis (`pwp_weaken`, `pwp_weaken_hyp`,
  `pwp_weaken_wand`, `pwp_sub`, `pwp_sub_iface`); between decoders that agree on the labels
  admitted by the names of the domain the weakest precondition is the same (`gwp_congr_dec`);
* a change of interface under a persistent proposition (`gwp_mono_iface_pers`), the bridge from
  a per-instance interface to a static family over tokens (`gwp_of_instance`,
  `NoStepIndex/Core/Program/Call.lean`);
* a hypothesis usable at once is an interface with the constant family of operations
  (`gwp_iff_pwp_const`).

Linking, also by simulation, is in `NoStepIndex/Core/Program/Link.lean`. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

section

variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}

/-! ## Simulation

The image of a weakest precondition under a left adjoint `ρ` (a Galois connection) into another
complete lattice that maps the closure `wpClo S d` into a closure `clo₂` is below `gpaco` of a
step `F₂` up to `clo₂` (for instance a weakest precondition over another domain, against another
interface, or in another logic):

* `gwp_sim`, at any hypotheses, if the image of one step from every family `x` is below the
  target with the image of `x` as its guarded hypothesis (the step is simulated parametrically);
* `pwp_bot_sim`, at the empty hypotheses, if the image of one step from the weakest precondition
  itself is below the target at every guarded hypothesis that contains the image of the weakest
  precondition. Against every interface: no compatibility of the closure with the step is needed,
  since the weakest precondition at the empty hypotheses is always below the closure of one step
  from itself (`Lattice.gpaco_bot_le_rclo_step`). -/

section simulation

variable {L₂ : Type _} [Lattice.CompleteLattice L₂] {F₂ clo₂ : L₂ → L₂}
  {ρ : (NSet Nm × Expr × (Val → PROP) → PROP) → L₂}
  {ρ' : L₂ → NSet Nm × Expr × (Val → PROP) → PROP}
  {r g : NSet Nm × Expr × (Val → PROP) → PROP} {r₂ g₂ : L₂}

omit [BIAffine PROP] in
/-- **Simulation.** For a Galois connection `ρ x ≤ y ↔ x ≤ ρ' y` whose left adjoint maps the
closure of the weakest precondition into `clo₂` (`hclo`) and one step into
`gpaco F₂ clo₂ r₂ (ρ x)` (`hstep`), the image of `gwp S d J r g` is below `gpaco F₂ clo₂ r₂ g₂`
when the image of `r` is (`hr`) and the image of `g` is below `g₂` (`hg`). -/
theorem gwp_sim (hF₂ : Lattice.Monotone F₂) (hclo₂ : Lattice.Monotone clo₂)
    (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y)
    (hclo : ∀ x, ρ (wpClo S d x) ≤ clo₂ (ρ x))
    (hstep : ∀ x, ρ (wpStep S d J x) ≤ Lattice.gpaco F₂ clo₂ r₂ (ρ x))
    (hr : ρ r ≤ Lattice.gpaco F₂ clo₂ r₂ g₂) (hg : ρ g ≤ g₂) :
    ρ (fun a => gwp S d J r g a.1 a.2.1 a.2.2) ≤ Lattice.gpaco F₂ clo₂ r₂ g₂ :=
  Lattice.gpaco_sim wpStep_monotone hF₂ hclo₂ hρ hclo hstep hr hg

omit [BIAffine PROP] in
/-- The weakest precondition at the empty hypotheses, as a family, is `gpaco` at the least
hypotheses. -/
theorem pwp_bot_eq_gpaco :
    (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) =
      Lattice.gpaco (wpStep S d J) (wpClo S d) Lattice.bot Lattice.bot := by
  show Lattice.gpaco (wpStep S d J) (wpClo S d) noHyp noHyp = _
  rw [noHyp_eq_bot]

omit [BIAffine PROP] in
/-- **Simulation from the weakest precondition at the empty hypotheses.** For a Galois connection
`ρ x ≤ y ↔ x ≤ ρ' y` whose left adjoint maps the closure of the weakest precondition into `clo₂`
(`hclo`), the image of the weakest precondition at the empty hypotheses is below
`gpaco F₂ clo₂ r₂ g₂` if the image of one step from it is below `gpaco F₂ clo₂ r₂ g₂'` for every
`g₂' ≥ g₂` that contains the image of the weakest precondition (`Lattice.gpaco_bot_sim`).
Against every interface: the closure need not be compatible with the step. -/
theorem pwp_bot_sim (hF₂ : Lattice.Monotone F₂) (hclo₂ : Lattice.Monotone clo₂)
    (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y)
    (hclo : ∀ x, ρ (wpClo S d x) ≤ clo₂ (ρ x))
    (h : ∀ g₂', g₂ ≤ g₂' → ρ (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) ≤ g₂' →
      ρ (wpStep S d J fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) ≤
        Lattice.gpaco F₂ clo₂ r₂ g₂') :
    ρ (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) ≤ Lattice.gpaco F₂ clo₂ r₂ g₂ := by
  rw [pwp_bot_eq_gpaco] at h ⊢
  exact Lattice.gpaco_bot_sim wpStep_monotone hF₂ hclo₂ hρ hclo h

end simulation

/-! ## Joint monotonicity

The weakest precondition is monotone in its whole world at once: the domain may grow, the
decoder may change as long as every masked update stays one, the interface and the hypotheses
may be weakened, and the mask may grow (`gwp_sim` with the identity). Forked threads run at the
mask of the domain, which grows with it. No condition on the interface. -/

section world

variable {S' : NSet Nm} {d' : K → PROP} {J' : Iface PROP Nm Expr Val}
  {r g r' g' X X' : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- Joint monotonicity: a weakest precondition over the domain `S` at the decoder `d`, against
the interface `J`, with the hypotheses `r` and `g`, at the mask `E`, is one over a larger domain
`S'` at a decoder `d'` whose masked updates include those of `d` (`hfupd`), against an interface
`J'` that includes `J` (`hJ`), with larger hypotheses (`hr`, `hg`), at a larger mask `E'`. -/
theorem gwp_mono_world (hS : NSet.Subset S S')
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hJ : ∀ W a, J W a ⊢ J' W a) (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a)
    (hE : NSet.Subset E E') :
    gwp S d J r g E e Φ ⊢ gwp S' d' J' r' g' E' e Φ := by
  refine Entails.trans ?_ (gwp_mask_mono hE)
  refine Lattice.pi_le_iff_entails.1 (gwp_sim (ρ := fun x => x) (ρ' := fun x => x)
    (F₂ := wpStep S' d' J') (clo₂ := wpClo S' d') (r₂ := r') (g₂ := g') wpStep_monotone
    wpClo_monotone (fun _ _ => Iff.rfl) ?_ ?_ (Lattice.pi_le_iff_entails.2 fun a =>
      (hr a).trans (Lattice.pi_le_iff_entails.1 Lattice.gpaco_base a))
    (Lattice.pi_le_iff_entails.2 hg)) (E, e, Φ)
  · exact fun x => Lattice.pi_le_iff_entails.2 (wpClo_mono_world (W := x) hfupd)
  · intro x
    have hfork : ∀ e₁ Φ₁, x (S, e₁, Φ₁) ⊢
        Lattice.gupaco (wpStep S' d' J') (wpClo S' d') x (S', e₁, Φ₁) := by
      intro e₁ Φ₁
      iintro H
      iapply wpClo_gupaco_apply
      iapply weakenClo_wpClo
      iapply weakenClo_intro hS (Ψ := Φ₁)
      isplitl [H]
      · iapply le_gupaco_apply
        iexact H
      · iintro %v Hv
        imodintro
        iexact Hv
    refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
    refine ((hfupd _ _ _).trans (fupd_mono (or_mono ?_ ?_))).trans
      (Lattice.pi_le_iff_entails.1 (Lattice.gpaco_step wpStep_monotone) (E₀, e₀, Φ₀))
    · exact wpPre_mono_world hfupd (NSet.Subset.refl E₀) (fun _ _ => le_gupaco_apply _) hfork
    · exact (hJ _ _).trans (J'.mono (fun a => le_gupaco_apply a) _)

/-- Joint monotonicity of `pwp`. -/
theorem pwp_mono_world (hS : NSet.Subset S S')
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hJ : ∀ W a, J W a ⊢ J' W a) (hX : ∀ a, X a ⊢ X' a) (hE : NSet.Subset E E') :
    pwp S d J X E e Φ ⊢ pwp S' d' J' X' E' e Φ :=
  gwp_mono_world hS hfupd hJ (fun _ => .rfl) hX hE

/-- A weakest precondition over a domain is one over any larger domain. -/
theorem gwp_mono_domain (h : NSet.Subset S S') : gwp S d J r g E e Φ ⊢ gwp S' d J r g E e Φ :=
  gwp_mono_world h (fun _ _ _ => fupd_mono_domain h) (fun _ _ => .rfl) (fun _ => .rfl)
    (fun _ => .rfl) (NSet.Subset.refl E)

/-- `gwp_mono_domain` for `pwp`. -/
theorem pwp_mono_domain (h : NSet.Subset S S') : pwp S d J X E e Φ ⊢ pwp S' d J X E e Φ :=
  gwp_mono_domain h

/-- Reuse over a larger domain (note 1, §5): a weakest precondition over the domain `S` is one
over any enlargement `S ∪ T`, at any enlargement `E ∪ F` of the mask. Forked threads go from
the mask `S` to the mask `S ∪ T`. -/
theorem pwp_lift_domain {T F : NSet Nm} :
    pwp S d J X E e Φ ⊢ pwp (NSet.union S T) d J X (NSet.union E F) e Φ :=
  pwp_mono_domain (fun _ hk => Or.inl hk) |>.trans (gwp_mask_mono fun _ hk => Or.inl hk)

end world

/-! ## A change of interface under a persistent proposition

`gwp_mono_iface` changes the interface along a pure containment. A containment may hold only in
the presence of a persistent resource `P` (the token of an instance of a family, which a static
interface asks for at each call): then `P` is carried along, into the reduct and the forked
threads of every step of the program (`wpPre_sep_persistent`), into the continuations of every
operation, which needs the interface to frame `P` (`Iface.PersFrame`), and through the closure
(`gwp_sim` with the map `P ∗ ·`, whose right adjoint is `P -∗ ·`). No condition on the
interfaces. -/

section persFrame

variable {R : PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- Framing a proposition `P` onto a family is a left adjoint, with the wand from `P` as its
right adjoint: the Galois connection of the simulations along a frame (`gwp_mono_iface_pers`,
`pwp_link_frame`). -/
theorem frame_galois {P : PROP} (x y : NSet Nm × Expr × (Val → PROP) → PROP) :
    (fun a => iprop(P ∗ x a)) ≤ y ↔ x ≤ fun a => iprop(P -∗ y a) := by
  rw [Lattice.pi_le_iff_entails, Lattice.pi_le_iff_entails]
  exact ⟨fun h a => wand_intro (sep_comm.1.trans (h a)), fun h a => wand_elim_swap (h a)⟩

omit [BIUpdate PROP] in
/-- A persistent proposition distributes over a big separating conjunction. -/
theorem sep_bigSepL_of_persistent [Persistent R] {A : Type _} {l : List A} {Ψ : A → PROP} :
    R ∗ ([∗list] x ∈ l, Ψ x) ⊢ [∗list] x ∈ l, iprop(R ∗ Ψ x) :=
  (sep_mono_left (intuitionistically_of_intuitionistic.2.trans
    (bigSepL_intro fun _ _ _ => intuitionistically_elim))).trans bigSepL_sep_eqv.2

/-- A persistent proposition enters the continuations of a step of the program: the reduct and
every forked thread receive it. -/
theorem wpPre_sep_persistent [Persistent R] {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    R ∗ wpPre S d W (E, e, Φ) ⊢ wpPre S d (fun a => iprop(R ∗ W a)) (E, e, Φ) := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact sep_elim_right
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h]
    iintro ⟨#HR, H⟩ %σ HSI
    ihave H := H $$ HSI
    imod H with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    ihave H := H $$ %obs %e₂ %σ₂ %efs %hstep
    imod H with ⟨HSI, H, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H]
    · isplitr
      · iexact HR
      · iexact H
    · iapply sep_bigSepL_of_persistent
      isplitr
      · iexact HR
      · iexact Hefs

omit [ProgramG PROP State Val] in
/-- A persistent proposition enters the closure of the weakest precondition. -/
theorem wpClo_sep_persistent [Persistent R] {W : NSet Nm × Expr × (Val → PROP) → PROP}
    (a : NSet Nm × Expr × (Val → PROP)) :
    R ∗ wpClo S d W a ⊢ wpClo S d (fun a => iprop(R ∗ W a)) a := by
  obtain ⟨E, e, Φ⟩ := a
  refine sep_or_left.1.trans (or_mono ?_ (sep_or_left.1.trans (or_mono ?_ fupd_frame_left)))
  · dsimp only [bindClo]
    iintro ⟨#HR, %ctx, %e₀, %Ψ, %h, H, HK⟩
    iexists ctx, e₀, Ψ
    isplitr
    · ipureintro; exact h
    isplitl [H]
    · isplitr
      · iexact HR
      · iexact H
    · iintro %v HΨ
      isplitr
      · iexact HR
      · iapply HK
        iexact HΨ
  · dsimp only [weakenClo]
    iintro ⟨#HR, %E', %Ψ, %h, H, HK⟩
    iexists E', Ψ
    isplitr
    · ipureintro; exact h
    isplitl [H]
    · isplitr
      · iexact HR
      · iexact H
    · iexact HK

/-- Monotonicity in the interface under a persistent proposition: if, given `P`, every operation
of `J` is an operation of `J'` whose continuations receive `P` (`h`), then `P` and a weakest
precondition against `J` give one against `J'`, at the same hypotheses. The containment of a
per-instance interface in a family over tokens, under the token, is of this form
(`gwp_of_instance`, `NoStepIndex/Core/Program/Call.lean`). -/
theorem gwp_mono_iface_pers {P : PROP} [Persistent P] {J' : Iface PROP Nm Expr Val}
    {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ W a, P ∗ J W a ⊢ J' (fun a => iprop(P ∗ W a)) a) :
    P ∗ gwp S d J r g E e Φ ⊢ gwp S d J' r g E e Φ := by
  refine Lattice.pi_le_iff_entails.1 (gwp_sim (ρ := fun x a => iprop(P ∗ x a))
    (ρ' := fun y a => iprop(P -∗ y a)) (F₂ := wpStep S d J') (clo₂ := wpClo S d) (r₂ := r)
    (g₂ := g) wpStep_monotone wpClo_monotone frame_galois ?_ ?_ ?_ ?_) (E, e, Φ)
  · exact fun x => Lattice.pi_le_iff_entails.2 (wpClo_sep_persistent (W := x))
  · intro x
    refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
    show iprop(P ∗ wpStep S d J x (E₀, e₀, Φ₀)) ⊢
      gwp S d J' r (fun a => iprop(P ∗ x a)) E₀ e₀ Φ₀
    refine (sep_mono_right wpStep_elim).trans (Entails.trans ?_ gwp_step)
    refine fupd_frame_left.trans ((fupd_mono (sep_or_left.1.trans (or_mono ?_ ?_))).trans
      wpStep_intro)
    · exact wpPre_sep_persistent.trans
        (wpPre_mono (fun ⟨_, _, _⟩ => gwp_base (r := fun a => iprop(P ∗ x a))) _)
    · exact (h _ _).trans (J'.mono (fun ⟨_, _, _⟩ => gwp_base (r := fun a => iprop(P ∗ x a))) _)
  · exact Lattice.pi_le_iff_entails.2 fun ⟨_, _, _⟩ => sep_elim_right.trans gwp_base
  · exact Lattice.pi_le_iff_entails.2 fun _ => sep_elim_right

end persFrame

/-! ## An unguarded hypothesis is a constant interface

The hypothesis `r` of `gwp`, usable at once, is the constant interface `Iface.const r`: an
operation that stops the proof whatever its continuations. Both directions are `gwp_sim` with the
identity: an operation of `Iface.const r` is `r` after a masked update, which the closure
absorbs; `r` is an operation of `Iface.const r` after no step. -/

section const

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- The hypothesis usable at once is the constant interface. -/
theorem gwp_iff_pwp_const :
    gwp S d J r g E e Φ ⊣⊢ pwp S d (J ∪ Iface.const r) g E e Φ := by
  constructor
  · refine Lattice.pi_le_iff_entails.1 (gwp_sim (ρ := fun x => x) (ρ' := fun x => x)
      (F₂ := wpStep S d (J ∪ Iface.const r)) (clo₂ := wpClo S d) (r₂ := ⊥) (g₂ := g)
      wpStep_monotone wpClo_monotone (fun _ _ => Iff.rfl) (fun _ => Lattice.le_refl _) ?_ ?_
      (Lattice.le_refl _)) (E, e, Φ)
    · intro x
      refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
      refine (fupd_mono (or_elim ?_ ?_)).trans fupd_gwp
      · exact (wpPre_mono (fun ⟨_, _, _⟩ => gwp_base) _).trans wpPre_gwp
      · refine Entails.trans ?_ (iface_gwp (J := J ∪ Iface.const r))
        refine Entails.trans ?_ ((J ∪ Iface.const r).mono (fun ⟨_, _, _⟩ => gwp_base) _)
        exact or_intro_l
    · refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
      refine Entails.trans ?_ (iface_gwp (J := J ∪ Iface.const r) (r := ⊥) (g := g))
      exact or_intro_r
  · refine Lattice.pi_le_iff_entails.1 (gwp_sim (ρ := fun x => x) (ρ' := fun x => x)
      (F₂ := wpStep S d J) (clo₂ := wpClo S d) (r₂ := r) (g₂ := g)
      wpStep_monotone wpClo_monotone (fun _ _ => Iff.rfl) (fun _ => Lattice.le_refl _) ?_
      (Lattice.pi_le_iff_entails.2 fun _ => false_elim) (Lattice.le_refl _)) (E, e, Φ)
    intro x
    refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
    refine (fupd_mono (or_elim ?_ (or_elim ?_ gwp_base))).trans fupd_gwp
    · exact (wpPre_mono (fun ⟨_, _, _⟩ => gwp_base) _).trans wpPre_gwp
    · exact (J.mono (fun ⟨_, _, _⟩ => gwp_base) _).trans iface_gwp

end const

end

/-! ## Monotonicity along extensions of worlds -/

section world

variable {S S' : NSet Nm} {d d' : K → PROP} {J J' : Iface PROP Nm Expr Val}
  {X : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr} {Φ Ψ : Val → PROP}

/-- A specification proved in a world is one in every larger world: a weakest precondition at
the empty hypothesis is one in every extension of the world, against every larger interface, at
every larger mask and at every hypothesis. -/
theorem pwp_weaken (hw : SubWorld S d S' d') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ⊢ pwp S' d' J' X E' e Φ :=
  pwp_mono_world hw.subset hw.fupd_le hJ (fun _ => false_elim) hE

/-- `pwp_weaken` with the postcondition weakened by a wand. -/
theorem pwp_weaken_wand (hw : SubWorld S d S' d') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp S' d' J' X E' e Ψ :=
  pwp_wand.trans (pwp_weaken hw hJ hE)

/-- `pwp_weaken` for an interface contained in the other, found by instance search. -/
theorem pwp_sub [Iface.Sub J J'] (hw : SubWorld S d S' d') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ⊢ pwp S' d' J' X E' e Φ :=
  pwp_weaken hw Iface.Sub.le hE

omit [BIAffine PROP] in
/-- Weakening of the interface alone, to an interface that contains it, found by instance
search: in the same world, at the same mask and at every hypothesis (`gwp_mono_iface`). -/
theorem pwp_sub_iface [Iface.Sub J J'] : pwp S d J X E e Φ ⊢ pwp S d J' X E e Φ :=
  gwp_mono_iface Iface.Sub.le

/-- `pwp_weaken` at any hypothesis: a weakest precondition with the hypothesis `X` is one in
every extension of the world, against every larger interface, at every larger mask, with every
hypothesis `X'` that contains `X` (at every larger mask; `pwp_mono_world` needs it only at the
same mask). -/
theorem pwp_weaken_hyp {X' : NSet Nm × Expr × (Val → PROP) → PROP} (hw : SubWorld S d S' d')
    (hJ : J ≤ J') (hX : ∀ E E' e Φ, NSet.Subset E E' → X (E, e, Φ) ⊢ X' (E', e, Φ))
    (hE : NSet.Subset E E') : pwp S d J X E e Φ ⊢ pwp S' d' J' X' E' e Φ :=
  pwp_mono_world hw.subset hw.fupd_le hJ (fun ⟨E, e, Φ⟩ => hX E E e Φ (NSet.Subset.refl E)) hE

/-- The weakest precondition over `S` depends on the decoder only at the labels admitted by the
names of `S`, against every interface and at all hypotheses: the decoder occurs only in the
masked updates over `S`, which decoders that agree there make equivalent (`gwp_mono_world`). -/
theorem gwp_congr_dec {r g : NSet Nm × Expr × (Val → PROP) → PROP} (h : DecAgree S d d') :
    gwp S d J r g E e Φ ⊣⊢ gwp S d' J r g E e Φ :=
  ⟨gwp_mono_world (NSet.Subset.refl S) (SubWorld.of_decAgree h).fupd_le (fun _ _ => .rfl)
      (fun _ => .rfl) (fun _ => .rfl) (NSet.Subset.refl E),
    gwp_mono_world (NSet.Subset.refl S) (SubWorld.of_decAgree h.symm).fupd_le (fun _ _ => .rfl)
      (fun _ => .rfl) (fun _ => .rfl) (NSet.Subset.refl E)⟩

end world

end NoStepIndex
