module

public import NoStepIndex.ProgramLogic.WeakestPre.CallSpec
public import NoStepIndex.Model.Order.GPaco

/-! # One step and the up-to closure

One step of the weakest precondition against a call specification `J` (`wpStep S d J`): after a
masked update, a step of the program (`wpPre S d`) or a call of `J` (`CallSpec.call`). The weakest
precondition (`ProgramLogic/WeakestPre/WeakestPre.lean`) is generalized parameterized coinduction of
this step with the up-to closure `wpClo S d`: bind, the weakening of the mask and of the
postcondition, and a masked update in front, none of which depends on `J`. Bind and weakening move
under one step, of the program and of a call alike, so the closure is weakly compatible with the
step (`wpClo_wcompatible`). See `docs/consistent-knowledge.md` §2.4. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

/-! ## One step -/

/-- One step of the weakest precondition against `J`, over the domain `S` at the decoder `d`: after
a masked update with an unchanged mask, a step of the program into `W` or a call of `J` whose
continuation is in `W`. -/
def wpStep (S : NSet Nm) (d : K → PROP) (J : CallSpec PROP Nm Expr Val)
    (W : Conf PROP Nm Expr Val → PROP) : Conf PROP Nm Expr Val → PROP
  | (E, e, Φ) => fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J.call W (E, e, Φ))

variable {S : NSet Nm} {d : K → PROP} {J : CallSpec PROP Nm Expr Val}

section wpStep

variable {W : Conf PROP Nm Expr Val → PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

theorem wpStep_eq :
    wpStep S d J W (E, e, Φ) = fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J.call W (E, e, Φ)) :=
  rfl

theorem wpStep_elim :
    wpStep S d J W (E, e, Φ) ⊢ fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J.call W (E, e, Φ)) :=
  .rfl

theorem wpStep_monotone : Lattice.Monotone (wpStep (Expr := Expr) S d J) := by
  rintro W W' h ⟨E, e, Φ⟩
  exact fupd_mono (or_mono (wpPre_monotone h _) (J.call_monotone h _))

theorem wpPre_wpStep : wpPre S d W (E, e, Φ) ⊢ wpStep S d J W (E, e, Φ) :=
  or_intro_l.trans fupd_intro

theorem call_wpStep : J.call W (E, e, Φ) ⊢ wpStep S d J W (E, e, Φ) :=
  or_intro_r.trans fupd_intro

theorem wpStep_empty :
    wpStep S d ∅ W (E, e, Φ) ⊣⊢ fupd S d E E (wpPre S d W (E, e, Φ)) :=
  ⟨fupd_mono (or_elim .rfl ((CallSpec.call_empty _).trans false_elim)), fupd_mono or_intro_l⟩

theorem wpStep_mono_callSpec {J' : CallSpec PROP Nm Expr Val} (h : J ≤ J')
    (a : Conf PROP Nm Expr Val) : wpStep S d J W a ⊢ wpStep S d J' W a := by
  obtain ⟨E, e, Φ⟩ := a
  exact fupd_mono (or_mono .rfl (CallSpec.call_le h _))

variable [BIAffine PROP]

/-- One step under an evaluation context, at a larger mask, with a frame `R`, into a larger family
(`hmono`), when each continuation with the frame is carried to the continuation in the context
(`hW`): `wpPre_bind` for a step of the program, `CallSpec.call_bind` for a call. -/
theorem wpStep_bind (ctx : Expr → Expr) [Context ctx] {E' : NSet Nm}
    {W' : Conf PROP Nm Expr Val → PROP} {Ψ : Val → PROP} {R : PROP} (he : toVal e = none)
    (hE : NSet.Subset E E') (hW : ∀ e₂, W (E, e₂, Ψ) ∗ R ⊢ W' (E', ctx e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    wpStep S d J W (E, e, Ψ) ∗ R ⊢ wpStep S d J W' (E', ctx e, Φ) := by
  rw [wpStep_eq, wpStep_eq]
  iintro ⟨H, HR⟩
  imod fupd_mask_mono hE $$ H with H
  imodintro
  icases H with (H | H)
  · ileft
    iapply wpPre_bind ctx (fun _ _ _ => .rfl) he hE hW fun _ _ => hmono _
    isplitl [H]
    · iexact H
    · iexact HR
  · iright
    iapply J.call_bind ctx hE hW hmono
    isplitl [H]
    · iexact H
    · iexact HR

/-- Weakening of one step: at a larger mask and through a wand from `Ψ` to `Φ`, into a larger family
(`hmono`), when each continuation with the wand is carried to the continuation at `E'` and `Φ`
(`hW`). -/
theorem wpStep_weaken {E' : NSet Nm} {W' : Conf PROP Nm Expr Val → PROP}
    {Ψ : Val → PROP} (hE : NSet.Subset E E')
    (hW : ∀ e₂, W (E, e₂, Ψ) ∗ (∀ v, Ψ v -∗ fupd S d E E (Φ v)) ⊢ W' (E', e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    wpStep S d J W (E, e, Ψ) ∗ (∀ v, Ψ v -∗ fupd S d E E (Φ v)) ⊢
      wpStep S d J W' (E', e, Φ) := by
  cases h : toVal e with
  | none => exact wpStep_bind (fun e => e) h hE hW hmono
  | some v =>
    obtain rfl := coe_of_toVal_eq_some h
    rw [wpStep_eq, wpStep_eq, wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    iintro ⟨H, HK⟩
    imod fupd_mask_mono hE $$ H with H
    imodintro
    icases H with (H | H)
    · ileft
      iapply fupd_mask_mono hE
      imod H
      iapply HK
      iexact H
    · iright
      iapply J.call_bind (fun e => e) hE hW hmono
      isplitl [H]
      · iexact H
      · iexact HK

/-- Monotonicity of one step in its domain and decoder, call specification, mask and postcondition:
the masked updates over `S` and `d` are ones over `S'` and `d'` (`hfupd`), and the continuation
(`hW`), the forked threads (`hfork`) and the family that a call mentions (`hmono`) are carried
over. -/
theorem wpStep_mono_fupdLe_post {S' : NSet Nm} {d' : K → PROP} {J' : CallSpec PROP Nm Expr Val}
    {W' : Conf PROP Nm Expr Val → PROP} {E' : NSet Nm} {Φ' : Val → PROP}
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hJ : J ≤ J') (hE : NSet.Subset E E') (hΦ : ∀ v, Φ v ⊢ Φ' v)
    (hW : ∀ e, W (E, e, Φ) ⊢ W' (E', e, Φ')) (hfork : ∀ e Φ, W (S, e, Φ) ⊢ W' (S', e, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    wpStep S d J W (E, e, Φ) ⊢ wpStep S' d' J' W' (E', e, Φ') :=
  (hfupd _ _ _).trans <| (fupd_mask_mono hE).trans <| fupd_mono <|
    or_mono (wpPre_mono_fupdLe_post hfupd hE hΦ hW hfork) <| (CallSpec.call_le hJ _).trans <|
      sep_emp.2.trans <| J'.call_bind (fun e => e) hE (fun e => sep_emp.1.trans (hW e)) hmono

end wpStep

/-! ## The up-to closure -/

/-- Bind: a configuration `(E, e, Ψ)` of `W` whose returned values continue in `W` under the
evaluation context `ctx` with the postcondition `Φ` gives `(E, ctx e, Φ)`. -/
def bindClo (W : Conf PROP Nm Expr Val → PROP) : Conf PROP Nm Expr Val → PROP
  | (E, e', Φ) => iprop(∃ (ctx : Expr → Expr) (e : Expr) (Ψ : Val → PROP),
      ⌜Context ctx ∧ e' = ctx e⌝ ∗ W (E, e, Ψ) ∗ ∀ v, Ψ v -∗ W (E, ctx (ofVal v), Φ))

/-- Weakening: a configuration `(E', e, Ψ)` of `W` at a smaller mask whose returned values give `Φ`
after a masked update at `E` gives `(E, e, Φ)`. -/
def weakenClo (S : NSet Nm) (d : K → PROP) (W : Conf PROP Nm Expr Val → PROP) :
    Conf PROP Nm Expr Val → PROP
  | (E, e, Φ) => iprop(∃ (E' : NSet Nm) (Ψ : Val → PROP), ⌜NSet.Subset E' E⌝ ∗ W (E', e, Ψ) ∗
      ∀ v, Ψ v -∗ fupd S d E' E' (Φ v))

/-- A masked update with an unchanged mask in front of a configuration of `W`. -/
def fupdClo (S : NSet Nm) (d : K → PROP) (W : Conf PROP Nm Expr Val → PROP) :
    Conf PROP Nm Expr Val → PROP
  | (E, e, Φ) => fupd S d E E (W (E, e, Φ))

/-- The up-to closure of the weakest precondition: the join of bind, weakening and masked
updates. -/
def wpClo (S : NSet Nm) (d : K → PROP) (W : Conf PROP Nm Expr Val → PROP) :
    Conf PROP Nm Expr Val → PROP := fun a =>
  iprop(bindClo W a ∨ weakenClo S d W a ∨ fupdClo S d W a)

section closure

variable {W : Conf PROP Nm Expr Val → PROP} {E E' : NSet Nm} {e e' : Expr}
  {Φ Ψ : Val → PROP}
omit [ProgramG PROP State Val]

omit [BIUpdate PROP] in
theorem bindClo_eq :
    bindClo W (E, e', Φ) = iprop(∃ (ctx : Expr → Expr) (e : Expr) (Ψ : Val → PROP),
      ⌜Context ctx ∧ e' = ctx e⌝ ∗ W (E, e, Ψ) ∗ ∀ v, Ψ v -∗ W (E, ctx (ofVal v), Φ)) :=
  rfl

theorem weakenClo_eq :
    weakenClo S d W (E, e, Φ) = iprop(∃ (E' : NSet Nm) (Ψ : Val → PROP), ⌜NSet.Subset E' E⌝ ∗
      W (E', e, Ψ) ∗ ∀ v, Ψ v -∗ fupd S d E' E' (Φ v)) :=
  rfl

theorem fupdClo_eq : fupdClo S d W (E, e, Φ) = fupd S d E E (W (E, e, Φ)) :=
  rfl

theorem wpClo_eq (a : Conf PROP Nm Expr Val) :
    wpClo S d W a = iprop(bindClo W a ∨ weakenClo S d W a ∨ fupdClo S d W a) :=
  rfl

omit [BIUpdate PROP] in
theorem bindClo_monotone :
    Lattice.Monotone (bindClo (PROP := PROP) (Nm := Nm) (Expr := Expr) (Val := Val)) := by
  rintro W W' h ⟨E, e', Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    sep_mono_right (sep_mono (h _) (forall_mono fun _ => wand_mono_right (h _)))

theorem weakenClo_monotone : Lattice.Monotone (weakenClo (Expr := Expr) (Val := Val) S d) := by
  rintro W W' h ⟨E, e, Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (sep_mono_left (h _))

theorem fupdClo_monotone : Lattice.Monotone (fupdClo (Expr := Expr) (Val := Val) S d) := by
  rintro W W' h ⟨E, e, Φ⟩
  exact fupd_mono (h _)

theorem wpClo_monotone : Lattice.Monotone (wpClo (Expr := Expr) (Val := Val) S d) :=
  fun _ _ h a =>
    or_mono (bindClo_monotone h a) (or_mono (weakenClo_monotone h a) (fupdClo_monotone h a))

omit [BIUpdate PROP] in
theorem bindClo_intro (ctx : Expr → Expr) [hctx : Context ctx] :
    W (E, e, Ψ) ∗ (∀ v, Ψ v -∗ W (E, ctx (ofVal v), Φ)) ⊢ bindClo W (E, ctx e, Φ) := by
  rw [bindClo_eq]
  iintro ⟨H, HK⟩
  iexists ctx, e, Ψ
  isplitr
  · ipureintro; exact ⟨hctx, rfl⟩
  isplitl [H]
  · iexact H
  · iexact HK

theorem weakenClo_intro (hE : NSet.Subset E' E) :
    W (E', e, Ψ) ∗ (∀ v, Ψ v -∗ fupd S d E' E' (Φ v)) ⊢ weakenClo S d W (E, e, Φ) := by
  rw [weakenClo_eq]
  iintro ⟨H, HK⟩
  iexists E', Ψ
  isplitr
  · ipureintro; exact hE
  isplitl [H]
  · iexact H
  · iexact HK

theorem bindClo_wpClo (a : Conf PROP Nm Expr Val) : bindClo W a ⊢ wpClo S d W a :=
  or_intro_l

theorem weakenClo_wpClo (a : Conf PROP Nm Expr Val) :
    weakenClo S d W a ⊢ wpClo S d W a :=
  or_intro_l.trans or_intro_r

theorem fupdClo_wpClo (a : Conf PROP Nm Expr Val) : fupdClo S d W a ⊢ wpClo S d W a :=
  or_intro_r.trans or_intro_r

theorem wpClo_mono_fupdLe {S' : NSet Nm} {d' : K → PROP}
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (a : Conf PROP Nm Expr Val) : wpClo S d W a ⊢ wpClo S' d' W a := by
  obtain ⟨E₀, e₀, Φ₀⟩ := a
  refine or_mono .rfl (or_mono ?_ (hfupd _ _ _))
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (sep_mono_right
    (forall_mono fun _ => wand_mono_right (hfupd _ _ _)))

end closure

/-! ## Generalized parameterized coinduction of the step -/

section gupaco

variable {W : Conf PROP Nm Expr Val → PROP}

theorem le_gupaco_apply (a : Conf PROP Nm Expr Val) :
    W a ⊢ Lattice.gupaco (wpStep S d J) (wpClo S d) W a :=
  Lattice.gpaco_base (r := W) a

theorem wpStep_le_gupaco_apply (a : Conf PROP Nm Expr Val) :
    wpStep S d J W a ⊢ Lattice.gupaco (wpStep S d J) (wpClo S d) W a :=
  Lattice.le_trans (wpStep_monotone Lattice.gpaco_base) (Lattice.gpaco_step wpStep_monotone) a

theorem wpClo_gupaco_apply (a : Conf PROP Nm Expr Val) :
    wpClo S d (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a ⊢
      Lattice.gupaco (wpStep S d J) (wpClo S d) W a :=
  Lattice.clo_gpaco_le wpClo_monotone a

end gupaco

/-! ## Weak compatibility -/

section compatible

variable {W : Conf PROP Nm Expr Val → PROP}

theorem fupdClo_wpStep (a : Conf PROP Nm Expr Val) :
    fupdClo S d (wpStep S d J W) a ⊢
      wpStep S d J (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a := by
  obtain ⟨E, e, Φ⟩ := a
  refine Entails.trans ?_
    (wpStep_monotone (fun a => le_gupaco_apply (S := S) (d := d) (J := J) (W := W) a) (E, e, Φ))
  exact fupd_trans

variable [BIAffine PROP]

theorem bindClo_wpStep (a : Conf PROP Nm Expr Val) :
    bindClo (wpStep S d J W) a ⊢
      wpStep S d J (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a := by
  obtain ⟨E, e', Φ⟩ := a
  rw [bindClo_eq]
  iintro ⟨%ctx, %e, %Ψ, %h, H, HK⟩
  obtain ⟨hctx, rfl⟩ := h
  haveI := hctx
  cases h : toVal e with
  | none =>
    -- A configuration of `W` under the context, with the continuation, is in bind.
    have hB : ∀ e₁, iprop(W (E, e₁, Ψ) ∗ ∀ v, Ψ v -∗ wpStep S d J W (E, ctx (ofVal v), Φ)) ⊢
        Lattice.gupaco (wpStep S d J) (wpClo S d) W (E, ctx e₁, Φ) := fun e₁ => by
      iintro ⟨H, HK⟩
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
    iapply wpStep_bind ctx h (NSet.Subset.refl E) hB le_gupaco_apply
    isplitl [H]
    · iexact H
    · iexact HK
  | some v =>
    -- At a value, the continuation takes the step.
    obtain rfl := coe_of_toVal_eq_some h
    rw [wpStep_eq (W := Lattice.gupaco (wpStep S d J) (wpClo S d) W)]
    icases wpStep_elim $$ H with H
    imod H
    icases H with (H | H)
    · rw [wpPre_of_toVal_some h]
      imod H
      ihave HK := HK $$ %v H
      icases wpStep_elim $$ HK with HK
      imod HK
      imodintro
      iapply or_mono (wpPre_monotone (fun a => le_gupaco_apply a) _)
        (J.call_monotone (fun a => le_gupaco_apply a) _)
      iexact HK
    · iexfalso
      iapply CallSpec.call_not_value
      iexact H

theorem weakenClo_wpStep (a : Conf PROP Nm Expr Val) :
    weakenClo S d (wpStep S d J W) a ⊢
      wpStep S d J (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a := by
  obtain ⟨E, e, Φ⟩ := a
  refine exists_elim fun E' => exists_elim fun Ψ => pure_elim _ sep_elim_left fun hE =>
    sep_elim_right.trans (wpStep_weaken hE (fun _ => ?_) le_gupaco_apply)
  -- A configuration of `W` at the smaller mask, with the weakening, is in weakening.
  exact (sep_mono_left (le_gupaco_apply _)).trans <| (weakenClo_intro hE).trans <|
    (weakenClo_wpClo _).trans (wpClo_gupaco_apply _)

/-- The closure of the weakest precondition is weakly compatible with its step. -/
theorem wpClo_wcompatible : Lattice.WCompatible (wpStep S d J) (wpClo S d) :=
  ⟨wpClo_monotone, fun _ a =>
    or_elim (bindClo_wpStep a) (or_elim (weakenClo_wpStep a) (fupdClo_wpStep a))⟩

end compatible

end NoStepIndex

end
