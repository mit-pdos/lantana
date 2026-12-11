import NoStepIndex.Core.Program.Iface
import NoStepIndex.Core.Fixpoint.BIFix
import NoStepIndex.Core.Fixpoint.GPaco

/-! # One step and the closure

One step of the weakest precondition against an interface `J` (`wpStep S d J`): after a masked
update, a step of the program (the step functional `wpPre S d`,
`NoStepIndex/Core/Program/Core.lean`) or an operation of the interface. The weakest precondition
(`NoStepIndex/Core/Program/Judgment.lean`) is generalized parameterized coinduction of this step up
to the closure `wpClo S d`, the join of bind (`bindClo`), the weakening of the mask and of the
postcondition (`weakenClo`) and a masked update in front (`fupdClo`); the closure does not depend
on the interface.

Against a composable interface (`Iface.Composable`) the closure is weakly compatible with the
step (`wpClo_wcompatible`): bind and weakening move under the step of the program and under an
operation. This is what makes the weakest precondition at the empty hypotheses the greatest
fixed point of the step (`pwp_eq_gfp`). -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

/-! ## One step -/

/-- One step of the weakest precondition against the interface `J`, over the domain `S` at the
decoder `d`: after a masked update with an unchanged mask, either a step of the program (the
step functional `wpPre S d`) into the family `W`, or an operation of the interface whose
continuations are in `W`. -/
def wpStep (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val)
    (W : NSet Nm × Expr × (Val → PROP) → PROP) : NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ))

variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}

section wpStep

variable {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- One step of the weakest precondition, at a configuration. -/
theorem wpStep_eq :
    wpStep S d J W (E, e, Φ) = fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ)) :=
  rfl

omit [BIAffine PROP] in
/-- One step of the weakest precondition, unfolded. -/
theorem wpStep_elim :
    wpStep S d J W (E, e, Φ) ⊢ fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ)) :=
  .rfl

omit [BIAffine PROP] in
/-- `wpStep` is monotone. -/
theorem wpStep_mono : Mono (wpStep (Expr := Expr) S d J) := by
  rintro X Y h ⟨E, e, Φ⟩
  exact fupd_mono (or_mono (wpPre_mono h _) (J.mono h _))

omit [BIAffine PROP] in
/-- A step of the program is one step of the weakest precondition. -/
theorem wpPre_wpStep : wpPre S d W (E, e, Φ) ⊢ wpStep S d J W (E, e, Φ) :=
  or_intro_l.trans fupd_intro

omit [BIAffine PROP] in
/-- An operation of the interface is one step of the weakest precondition. -/
theorem iface_wpStep : J W (E, e, Φ) ⊢ wpStep S d J W (E, e, Φ) :=
  or_intro_r.trans fupd_intro

end wpStep

/-! ## The closure

The weakest precondition is taken up to three closures on families of configurations: bind
(`bindClo`), the weakening of the mask and of the postcondition (`weakenClo`, the masked update
of the postcondition at the smaller mask), and a masked update in front (`fupdClo`). Their join is
`wpClo S d`. They do not depend on the interface. -/

/-- Bind: a configuration `(E, e, Ψ)` of `W` whose returned values continue in `W` under the
evaluation context `ctx`, with the postcondition `Φ`, gives the configuration `(E, ctx e, Φ)`. -/
def bindClo (W : NSet Nm × Expr × (Val → PROP) → PROP) : NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e', Φ) => iprop(∃ (ctx : Expr → Expr) (e : Expr) (Ψ : Val → PROP),
      ⌜Context ctx ∧ e' = ctx e⌝ ∗ W (E, e, Ψ) ∗ ∀ v, Ψ v -∗ W (E, ctx (ofVal v), Φ))

/-- Weakening of the mask and of the postcondition: a configuration `(E', e, Ψ)` of `W` at a
smaller mask, whose returned values give `Φ` after a masked update at `E'`, gives the
configuration `(E, e, Φ)`. -/
def weakenClo (S : NSet Nm) (d : K → PROP) (W : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => iprop(∃ (E' : NSet Nm) (Ψ : Val → PROP), ⌜NSet.Subset E' E⌝ ∗ W (E', e, Ψ) ∗
      ∀ v, Ψ v -∗ fupd S d E' E' (Φ v))

/-- A masked update with an unchanged mask in front of a configuration of `W`. -/
def fupdClo (S : NSet Nm) (d : K → PROP) (W : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => fupd S d E E (W (E, e, Φ))

/-- The closure of the weakest precondition: bind, weakening, masked updates. -/
def wpClo (S : NSet Nm) (d : K → PROP) (W : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP := fun a =>
  iprop(bindClo W a ∨ weakenClo S d W a ∨ fupdClo S d W a)

section closure

variable {W : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr}
  {Φ Ψ : Val → PROP}

omit [BIAffine PROP] [BIUpdate PROP] [ProgramG PROP State Val] in
/-- Bind is monotone. -/
theorem bindClo_mono : Mono (bindClo (PROP := PROP) (Nm := Nm) (Expr := Expr) (Val := Val)) := by
  rintro W W' h ⟨E, e', Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    sep_mono_right (sep_mono (h _) (forall_mono fun _ => wand_mono_right (h _)))

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- Weakening is monotone. -/
theorem weakenClo_mono : Mono (weakenClo (Expr := Expr) (Val := Val) S d) := by
  rintro W W' h ⟨E, e, Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (sep_mono_left (h _))

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- A masked update in front is monotone. -/
theorem fupdClo_mono : Mono (fupdClo (Expr := Expr) (Val := Val) S d) := by
  rintro W W' h ⟨E, e, Φ⟩
  exact fupd_mono (h _)

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- The closure is monotone. -/
theorem wpClo_mono : Mono (wpClo (Expr := Expr) (Val := Val) S d) :=
  fun _ _ h a => or_mono (bindClo_mono h a) (or_mono (weakenClo_mono h a) (fupdClo_mono h a))

omit [BIAffine PROP] [BIUpdate PROP] [ProgramG PROP State Val] in
/-- An instance of bind. -/
theorem bindClo_intro (ctx : Expr → Expr) [hctx : Context ctx] :
    W (E, e, Ψ) ∗ (∀ v, Ψ v -∗ W (E, ctx (ofVal v), Φ)) ⊢ bindClo W (E, ctx e, Φ) := by
  dsimp only [bindClo]
  iintro ⟨H, HK⟩
  iexists ctx, e, Ψ
  isplitr
  · ipureintro; exact ⟨hctx, rfl⟩
  isplitl [H]
  · iexact H
  · iexact HK

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- An instance of weakening. -/
theorem weakenClo_intro (hE : NSet.Subset E' E) :
    W (E', e, Ψ) ∗ (∀ v, Ψ v -∗ fupd S d E' E' (Φ v)) ⊢ weakenClo S d W (E, e, Φ) := by
  dsimp only [weakenClo]
  iintro ⟨H, HK⟩
  iexists E', Ψ
  isplitr
  · ipureintro; exact hE
  isplitl [H]
  · iexact H
  · iexact HK

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- Bind is part of the closure. -/
theorem bindClo_wpClo (a : NSet Nm × Expr × (Val → PROP)) : bindClo W a ⊢ wpClo S d W a :=
  or_intro_l

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- Weakening is part of the closure. -/
theorem weakenClo_wpClo (a : NSet Nm × Expr × (Val → PROP)) :
    weakenClo S d W a ⊢ wpClo S d W a :=
  or_intro_l.trans or_intro_r

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- A masked update in front is part of the closure. -/
theorem fupdClo_wpClo (a : NSet Nm × Expr × (Val → PROP)) : fupdClo S d W a ⊢ wpClo S d W a :=
  or_intro_r.trans or_intro_r

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- The closure is monotone in the world: the domain and the decoder may change as long as every
masked update of the first is one of the second. -/
theorem wpClo_mono_world {S' : NSet Nm} {d' : K → PROP}
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (a : NSet Nm × Expr × (Val → PROP)) : wpClo S d W a ⊢ wpClo S' d' W a := by
  obtain ⟨E₀, e₀, Φ₀⟩ := a
  refine or_mono .rfl (or_mono ?_ (hfupd _ _ _))
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (sep_mono_right
    (forall_mono fun _ => wand_mono_right (hfupd _ _ _)))

end closure

/-! ## Generalized parameterized coinduction of the step -/

section gupaco

variable {W r g : NSet Nm × Expr × (Val → PROP) → PROP}

omit [BIAffine PROP] in
/-- The step is monotone, in the lattice of families. -/
theorem wpStep_monotone : Lattice.Monotone (wpStep (Expr := Expr) S d J) := wpStep_mono

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- The closure is monotone, in the lattice of families. -/
theorem wpClo_monotone : Lattice.Monotone (wpClo (Expr := Expr) (Val := Val) S d) := wpClo_mono

omit [BIAffine PROP] in
/-- A family is below its closure `gupaco`. -/
theorem le_gupaco_apply (a : NSet Nm × Expr × (Val → PROP)) :
    W a ⊢ Lattice.gupaco (wpStep S d J) (wpClo S d) W a :=
  Lattice.pi_le_iff_entails.1 Lattice.gpaco_base a

omit [BIAffine PROP] in
/-- A step into a family is in its closure `gupaco`. -/
theorem wpStep_le_gupaco_apply (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S d J W a ⊢ Lattice.gupaco (wpStep S d J) (wpClo S d) W a :=
  Lattice.pi_le_iff_entails.1
    (Lattice.le_trans (wpStep_monotone Lattice.gpaco_base) (Lattice.gpaco_step wpStep_monotone)) a

omit [BIAffine PROP] in
/-- `gupaco` is closed under the closure. -/
theorem wpClo_gupaco_apply (a : NSet Nm × Expr × (Val → PROP)) :
    wpClo S d (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a ⊢
      Lattice.gupaco (wpStep S d J) (wpClo S d) W a :=
  Lattice.pi_le_iff_entails.1 (Lattice.clo_gpaco_le wpClo_monotone) a

end gupaco

/-! ## Weak compatibility

For a composable interface, the closure commutes with one step up to `gupaco`: bind and weakening
move under the step of the program (by the evaluation context and the mask of the step) and under
an operation (by `Iface.Composable.ctx_frame`, and for weakening `Iface.MaskMono.mask_mono` on
the upward closure in the mask). -/

section compatible

variable [J.Composable] {W : NSet Nm × Expr × (Val → PROP) → PROP}

omit [BIAffine PROP] [J.Composable] in
/-- A masked update in front of one step is one step. -/
theorem fupdClo_wpStep (a : NSet Nm × Expr × (Val → PROP)) :
    fupdClo S d (wpStep S d J W) a ⊢
      wpStep S d J (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a := by
  obtain ⟨E, e, Φ⟩ := a
  refine Entails.trans ?_
    (wpStep_mono (fun a => le_gupaco_apply (S := S) (d := d) (J := J) (W := W) a) (E, e, Φ))
  exact fupd_trans

/-- Bind of one step is one step into bind. -/
theorem bindClo_wpStep (a : NSet Nm × Expr × (Val → PROP)) :
    bindClo (wpStep S d J W) a ⊢
      wpStep S d J (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a := by
  obtain ⟨E, e', Φ⟩ := a
  dsimp only [bindClo]
  rw [wpStep_eq]
  iintro ⟨%ctx, %e, %Ψ, %h, H, HK⟩
  obtain ⟨hctx, rfl⟩ := h
  haveI := hctx
  icases wpStep_elim $$ H with H
  imod H
  icases H with (H | HJ)
  · cases h : toVal e with
    | some v =>
      obtain rfl := coe_of_toVal_eq_some h
      rw [wpPre_of_toVal_some h]
      imod H
      ihave HK := HK $$ %v H
      icases wpStep_elim $$ HK with HK
      imod HK
      imodintro
      iapply or_mono (wpPre_mono (fun a => le_gupaco_apply a) _)
        (J.mono (fun a => le_gupaco_apply a) _)
      iexact HK
    | none =>
      imodintro
      ileft
      rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill h), wpPre_of_toVal_none h]
      iintro %σ HSI
      imod H $$ HSI with ⟨%hred, H⟩
      imodintro
      isplitr
      · ipureintro; exact Context.reducible_fill ctx hred
      iintro %obs %e₂' %σ₂ %efs %hstep
      obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv h hstep
      imod H $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, H, Hefs⟩
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [H HK]
      · iapply wpClo_gupaco_apply
        iapply bindClo_wpClo
        iapply bindClo_intro ctx (Ψ := Ψ)
        isplitl [H]
        · iapply le_gupaco_apply
          iexact H
        · iintro %v HΨ
          iapply wpStep_le_gupaco_apply
          iapply HK
          iexact HΨ
      · iapply bigSepL_mono fun _ => le_gupaco_apply _
        iexact Hefs
  · imodintro
    iright
    have hV : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop((∃ e₁, ⌜a = (E, ctx e₁, Φ)⌝ ∗ W (E, e₁, Ψ) ∗
          ∀ v, Ψ v -∗ wpStep S d J W (E, ctx (ofVal v), Φ)) ∨ W a) ⊢
        Lattice.gupaco (wpStep S d J) (wpClo S d) W a := by
      intro a
      refine or_elim ?_ (le_gupaco_apply a)
      iintro ⟨%e₁, %ha, H, HK⟩
      subst ha
      iapply wpClo_gupaco_apply
      iapply bindClo_wpClo
      iapply bindClo_intro ctx (Ψ := Ψ)
      isplitl [H]
      · iapply le_gupaco_apply
        iexact H
      · iintro %v HΨ
        iapply wpStep_le_gupaco_apply
        iapply HK
        iexact HΨ
    iapply J.mono hV
    iapply iface_ctx_frame (J := J) ctx (W := W) (Ψ := Ψ)
      (F := iprop(∀ v, Ψ v -∗ wpStep S d J W (E, ctx (ofVal v), Φ)))
    isplitl [HJ]
    · iexact HJ
    · iexact HK

/-- Weakening of one step is one step into weakening. -/
theorem weakenClo_wpStep (a : NSet Nm × Expr × (Val → PROP)) :
    weakenClo S d (wpStep S d J W) a ⊢
      wpStep S d J (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a := by
  obtain ⟨E, e, Φ⟩ := a
  dsimp only [weakenClo]
  rw [wpStep_eq]
  iintro ⟨%E', %Ψ, %hE, H, HK⟩
  icases wpStep_elim $$ H with H
  imod fupd_mask_mono hE $$ H with H
  icases H with (H | HJ)
  · cases h : toVal e with
    | some v =>
      obtain rfl := coe_of_toVal_eq_some h
      rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
      imodintro
      ileft
      iapply fupd_mask_mono hE
      imod H
      iapply HK
      iexact H
    | none =>
      imodintro
      ileft
      rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h]
      iintro %σ HSI
      imod fupd_mask_subset (S := S) (d := d) hE with Hclose
      imod H $$ HSI with ⟨%hred, H⟩
      imodintro
      isplitr
      · ipureintro; exact hred
      iintro %obs %e₂ %σ₂ %efs %hstep
      imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, H, Hefs⟩
      imod Hclose
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [H HK]
      · iapply wpClo_gupaco_apply
        iapply weakenClo_wpClo
        iapply weakenClo_intro hE (Ψ := Ψ)
        isplitl [H]
        · iapply le_gupaco_apply
          iexact H
        · iexact HK
      · iapply bigSepL_mono fun _ => le_gupaco_apply _
        iexact Hefs
  · imodintro
    iright
    -- The continuations, closed upwards in the mask.
    have hU : ∀ E₀ E₁ e₀ Φ₀, NSet.Subset E₀ E₁ →
        iprop(∃ E₂, ⌜NSet.Subset E₂ E₀⌝ ∗ Lattice.gupaco (wpStep S d J) (wpClo S d) W (E₂, e₀, Φ₀))
          ⊢ iprop(∃ E₂, ⌜NSet.Subset E₂ E₁⌝ ∗
            Lattice.gupaco (wpStep S d J) (wpClo S d) W (E₂, e₀, Φ₀)) := by
      intro E₀ E₁ e₀ Φ₀ h
      iintro ⟨%E₂, %h₂, H⟩
      iexists E₂
      isplitr
      · ipureintro; exact h₂.trans h
      · iexact H
    have hG : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop(∃ E₂, ⌜NSet.Subset E₂ a.1⌝ ∗
          Lattice.gupaco (wpStep S d J) (wpClo S d) W (E₂, a.2.1, a.2.2)) ⊢
        Lattice.gupaco (wpStep S d J) (wpClo S d) W a := by
      rintro ⟨E₁, e₁, Φ₁⟩
      iintro ⟨%E₂, %h₂, H⟩
      iapply wpClo_gupaco_apply
      iapply weakenClo_wpClo
      iapply weakenClo_intro h₂ (Ψ := Φ₁)
      isplitl [H]
      · iexact H
      · iintro %v Hv
        imodintro
        iexact Hv
    have hV : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop((∃ e₁, ⌜a = (E', e₁, Φ)⌝ ∗ W (E', e₁, Ψ) ∗
          ∀ v, Ψ v -∗ fupd S d E' E' (Φ v)) ∨ W a) ⊢
        iprop(∃ E₂, ⌜NSet.Subset E₂ a.1⌝ ∗
          Lattice.gupaco (wpStep S d J) (wpClo S d) W (E₂, a.2.1, a.2.2)) := by
      rintro ⟨E₁, e₁, Φ₁⟩
      refine or_elim ?_ ?_
      · iintro ⟨%e₂, %ha, H, HK⟩
        cases ha
        dsimp only
        iexists E'
        isplitr
        · ipureintro; exact NSet.Subset.refl _
        iapply wpClo_gupaco_apply
        iapply weakenClo_wpClo
        iapply weakenClo_intro (NSet.Subset.refl E') (Ψ := Ψ)
        isplitl [H]
        · iapply le_gupaco_apply
          iexact H
        · iexact HK
      · iintro H
        iexists E₁
        isplitr
        · ipureintro; exact NSet.Subset.refl _
        iapply le_gupaco_apply
        iexact H
    iapply J.mono hG
    iapply iface_mask_mono (J := J) (W := fun a => iprop(∃ E₂, ⌜NSet.Subset E₂ a.1⌝ ∗
      Lattice.gupaco (wpStep S d J) (wpClo S d) W (E₂, a.2.1, a.2.2))) hU hE
    iapply J.mono hV
    iapply iface_post_frame (J := J) (W := W) (Ψ := Ψ) (Φ := Φ)
      (F := iprop(∀ v, Ψ v -∗ fupd S d E' E' (Φ v)))
    isplitl [HJ]
    · iexact HJ
    · iexact HK

/-- **Weak compatibility**: for a composable interface, the closure of the weakest precondition
is weakly compatible with its step. -/
theorem wpClo_wcompatible : Lattice.WCompatible (wpStep S d J) (wpClo S d) :=
  ⟨wpClo_monotone, fun _ a =>
    or_elim (bindClo_wpStep a) (or_elim (weakenClo_wpStep a) (fupdClo_wpStep a))⟩

end compatible

end NoStepIndex
