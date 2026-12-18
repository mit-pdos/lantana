module

public import NoStepIndex.ProgramLogic.WeakestPre.CallSpec
public import NoStepIndex.Model.Order.GPaco

/-! # One step and the up-to closure

One step of the weakest precondition against a call specification `J` (`wpStep β d J`): after a
masked update, a step of the program (`wpPre β d`) or a call of `J` (`CallSpec.call`). The weakest
precondition (`ProgramLogic/WeakestPre/WeakestPre.lean`) is generalized parameterized coinduction of
this step with the up-to closure `wpClo β d`: bind, the weakening of the mask and of the
postcondition, and a masked update in front, none of which depends on `J`. Bind and weakening move
under one step, of the program and of a call alike, so the closure is weakly compatible with the
step (`wpClo_wcompatible`). See `docs/consistent-knowledge.md` §2.4. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode BigSepL Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]

/-! ## One step -/

/-- One step of the weakest precondition against `J`, under the bound `β` at the decoder `d`: after
a masked update with an unchanged mask, a step of the program into `W` or a call of `J` whose
continuation is in `W`. -/
def wpStep (β : Bound I) (d : Label I B GF U → IProp I B GF)
    (J : CallSpec (IProp I B GF) Expr Val) (W : Conf (IProp I B GF) Expr Val → IProp I B GF) :
    Conf (IProp I B GF) Expr Val → IProp I B GF
  | (E, e, Φ) => fupd β d E E iprop(wpPre β d W (E, e, Φ) ∨ J.call W (E, e, Φ))

variable {β : Bound I} {d : Label I B GF U → IProp I B GF} {J : CallSpec (IProp I B GF) Expr Val}

section wpStep

variable {W : Conf (IProp I B GF) Expr Val → IProp I B GF} {E : NSet Name} {e : Expr}
  {Φ : Val → IProp I B GF}

theorem wpStep_eq :
    wpStep β d J W (E, e, Φ) = fupd β d E E iprop(wpPre β d W (E, e, Φ) ∨ J.call W (E, e, Φ)) :=
  rfl

theorem wpStep_elim :
    wpStep β d J W (E, e, Φ) ⊢ fupd β d E E iprop(wpPre β d W (E, e, Φ) ∨ J.call W (E, e, Φ)) :=
  .rfl

theorem wpStep_monotone : Lattice.Monotone (wpStep (Expr := Expr) β d J) := by
  rintro W W' h ⟨E, e, Φ⟩
  exact fupd_mono (or_mono (wpPre_monotone h _) (J.call_monotone h _))

theorem wpPre_wpStep : wpPre β d W (E, e, Φ) ⊢ wpStep β d J W (E, e, Φ) :=
  or_intro_l.trans fupd_intro

theorem call_wpStep : J.call W (E, e, Φ) ⊢ wpStep β d J W (E, e, Φ) :=
  or_intro_r.trans fupd_intro

theorem wpStep_empty :
    wpStep β d ∅ W (E, e, Φ) ⊣⊢ fupd β d E E (wpPre β d W (E, e, Φ)) :=
  ⟨fupd_mono (or_elim .rfl ((CallSpec.call_empty _).trans false_elim)), fupd_mono or_intro_l⟩

theorem wpStep_mono_callSpec {J' : CallSpec (IProp I B GF) Expr Val} (h : J ≤ J')
    (a : Conf (IProp I B GF) Expr Val) : wpStep β d J W a ⊢ wpStep β d J' W a := by
  obtain ⟨E, e, Φ⟩ := a
  exact fupd_mono (or_mono .rfl (CallSpec.call_le h _))

/-- One step under an evaluation context, at a larger mask, with a frame `R`, into a larger family
(`hmono`), when each continuation with the frame is carried to the continuation in the context
(`hW`): `wpPre_bind` for a step of the program, `CallSpec.call_bind` for a call. -/
theorem wpStep_bind (ctx : Expr → Expr) [Context ctx] {E' : NSet Name}
    {W' : Conf (IProp I B GF) Expr Val → IProp I B GF} {Ψ : Val → IProp I B GF} {R : IProp I B GF}
    (he : toVal e = none) (hE : E ⊆ E') (hW : ∀ e₂, W (E, e₂, Ψ) ∗ R ⊢ W' (E', ctx e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    wpStep β d J W (E, e, Ψ) ∗ R ⊢ wpStep β d J W' (E', ctx e, Φ) := by
  rw [wpStep_eq, wpStep_eq]
  iintro ⟨H, HR⟩
  imod fupd_mask_mono hE $$ H with H
  imodintro
  icases H with (H | H)
  · ileft
    iapply wpPre_bind ctx (fun _ _ _ => .rfl) he hE hW fun _ _ => hmono _
    iframe H HR
  · iright
    iapply J.call_bind ctx hE hW hmono
    iframe H HR

/-- Weakening of one step: at a larger mask and through a wand from `Ψ` to `Φ`, into a larger family
(`hmono`), when each continuation with the wand is carried to the continuation at `E'` and `Φ`
(`hW`). -/
theorem wpStep_weaken {E' : NSet Name} {W' : Conf (IProp I B GF) Expr Val → IProp I B GF}
    {Ψ : Val → IProp I B GF} (hE : E ⊆ E')
    (hW : ∀ e₂, W (E, e₂, Ψ) ∗ (∀ v, Ψ v -∗ fupd β d E E (Φ v)) ⊢ W' (E', e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    wpStep β d J W (E, e, Ψ) ∗ (∀ v, Ψ v -∗ fupd β d E E (Φ v)) ⊢
      wpStep β d J W' (E', e, Φ) := by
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
      iapply HK $$ H
    · iright
      iapply J.call_bind (fun e => e) hE hW hmono
      iframe H HK

/-- Monotonicity of one step in its bound and decoder, call specification, mask and postcondition:
the masked updates under `β` at `d` are ones under `β'` at `d'` (`hfupd`), the continuation is
carried over (`hW`), and so are the forked threads, at the full mask, and the family that a call
mentions (`hmono`). -/
theorem wpStep_mono_fupdLe_post {β' : Bound I} {d' : Label I B GF U → IProp I B GF}
    {J' : CallSpec (IProp I B GF) Expr Val} {W' : Conf (IProp I B GF) Expr Val → IProp I B GF}
    {E' : NSet Name} {Φ' : Val → IProp I B GF}
    (hfupd : ∀ (E₁ E₂ : NSet Name) (P : IProp I B GF), fupd β d E₁ E₂ P ⊢ fupd β' d' E₁ E₂ P)
    (hJ : J ≤ J') (hE : E ⊆ E') (hΦ : ∀ v, Φ v ⊢ Φ' v)
    (hW : ∀ e, W (E, e, Φ) ⊢ W' (E', e, Φ')) (hmono : ∀ a, W a ⊢ W' a) :
    wpStep β d J W (E, e, Φ) ⊢ wpStep β' d' J' W' (E', e, Φ') :=
  (hfupd _ _ _).trans <| (fupd_mask_mono hE).trans <| fupd_mono <|
    or_mono (wpPre_mono_fupdLe_post hfupd hE hΦ hW fun _ _ => hmono _) <|
      (CallSpec.call_le hJ _).trans <| sep_emp.2.trans <|
        J'.call_bind (fun e => e) hE (fun e => sep_emp.1.trans (hW e)) hmono

end wpStep

/-! ## The up-to closure -/

/-- Bind: a configuration `(E, e, Ψ)` of `W` whose returned values continue in `W` under the
evaluation context `ctx` with the postcondition `Φ` gives `(E, ctx e, Φ)`. -/
def bindClo (W : Conf (IProp I B GF) Expr Val → IProp I B GF) :
    Conf (IProp I B GF) Expr Val → IProp I B GF
  | (E, e', Φ) => iprop(∃ (ctx : Expr → Expr) (e : Expr) (Ψ : Val → IProp I B GF),
      ⌜Context ctx ∧ e' = ctx e⌝ ∗ W (E, e, Ψ) ∗ ∀ v, Ψ v -∗ W (E, ctx (ofVal v), Φ))

/-- Weakening: a configuration `(E', e, Ψ)` of `W` at a smaller mask whose returned values give `Φ`
after a masked update at `E` gives `(E, e, Φ)`. -/
def weakenClo (β : Bound I) (d : Label I B GF U → IProp I B GF)
    (W : Conf (IProp I B GF) Expr Val → IProp I B GF) : Conf (IProp I B GF) Expr Val → IProp I B GF
  | (E, e, Φ) => iprop(∃ (E' : NSet Name) (Ψ : Val → IProp I B GF), ⌜E' ⊆ E⌝ ∗ W (E', e, Ψ) ∗
      ∀ v, Ψ v -∗ fupd β d E' E' (Φ v))

/-- A masked update with an unchanged mask in front of a configuration of `W`. -/
def fupdClo (β : Bound I) (d : Label I B GF U → IProp I B GF)
    (W : Conf (IProp I B GF) Expr Val → IProp I B GF) : Conf (IProp I B GF) Expr Val → IProp I B GF
  | (E, e, Φ) => fupd β d E E (W (E, e, Φ))

/-- The up-to closure of the weakest precondition: the join of bind, weakening and masked
updates. -/
def wpClo (β : Bound I) (d : Label I B GF U → IProp I B GF)
    (W : Conf (IProp I B GF) Expr Val → IProp I B GF) :
    Conf (IProp I B GF) Expr Val → IProp I B GF := fun a =>
  iprop(bindClo W a ∨ weakenClo β d W a ∨ fupdClo β d W a)

section closure

variable {W : Conf (IProp I B GF) Expr Val → IProp I B GF} {E E' : NSet Name} {e e' : Expr}
  {Φ Ψ : Val → IProp I B GF}
omit [ProgramG (IProp I B GF) State Val]

theorem bindClo_eq :
    bindClo W (E, e', Φ) = iprop(∃ (ctx : Expr → Expr) (e : Expr) (Ψ : Val → IProp I B GF),
      ⌜Context ctx ∧ e' = ctx e⌝ ∗ W (E, e, Ψ) ∗ ∀ v, Ψ v -∗ W (E, ctx (ofVal v), Φ)) :=
  rfl

theorem weakenClo_eq :
    weakenClo β d W (E, e, Φ) = iprop(∃ (E' : NSet Name) (Ψ : Val → IProp I B GF), ⌜E' ⊆ E⌝ ∗
      W (E', e, Ψ) ∗ ∀ v, Ψ v -∗ fupd β d E' E' (Φ v)) :=
  rfl

theorem fupdClo_eq : fupdClo β d W (E, e, Φ) = fupd β d E E (W (E, e, Φ)) :=
  rfl

theorem wpClo_eq (a : Conf (IProp I B GF) Expr Val) :
    wpClo β d W a = iprop(bindClo W a ∨ weakenClo β d W a ∨ fupdClo β d W a) :=
  rfl

theorem bindClo_monotone :
    Lattice.Monotone (bindClo (I := I) (B := B) (GF := GF) (Expr := Expr) (Val := Val)) := by
  rintro W W' h ⟨E, e', Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    sep_mono_right (sep_mono (h _) (forall_mono fun _ => wand_mono_right (h _)))

theorem weakenClo_monotone : Lattice.Monotone (weakenClo (Expr := Expr) (Val := Val) β d) := by
  rintro W W' h ⟨E, e, Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (sep_mono_left (h _))

theorem fupdClo_monotone : Lattice.Monotone (fupdClo (Expr := Expr) (Val := Val) β d) := by
  rintro W W' h ⟨E, e, Φ⟩
  exact fupd_mono (h _)

theorem wpClo_monotone : Lattice.Monotone (wpClo (Expr := Expr) (Val := Val) β d) :=
  fun _ _ h a =>
    or_mono (bindClo_monotone h a) (or_mono (weakenClo_monotone h a) (fupdClo_monotone h a))

theorem bindClo_intro (ctx : Expr → Expr) [hctx : Context ctx] :
    W (E, e, Ψ) ∗ (∀ v, Ψ v -∗ W (E, ctx (ofVal v), Φ)) ⊢ bindClo W (E, ctx e, Φ) := by
  rw [bindClo_eq]
  iintro ⟨H, HK⟩
  iexists ctx, e, Ψ
  iframe H HK
  ipureintro
  exact ⟨hctx, rfl⟩

theorem weakenClo_intro (hE : E' ⊆ E) :
    W (E', e, Ψ) ∗ (∀ v, Ψ v -∗ fupd β d E' E' (Φ v)) ⊢ weakenClo β d W (E, e, Φ) := by
  rw [weakenClo_eq]
  iintro ⟨H, HK⟩
  iexists E', Ψ
  iframe %hE H HK

theorem bindClo_wpClo (a : Conf (IProp I B GF) Expr Val) : bindClo W a ⊢ wpClo β d W a :=
  or_intro_l

theorem weakenClo_wpClo (a : Conf (IProp I B GF) Expr Val) :
    weakenClo β d W a ⊢ wpClo β d W a :=
  or_intro_l.trans or_intro_r

theorem fupdClo_wpClo (a : Conf (IProp I B GF) Expr Val) : fupdClo β d W a ⊢ wpClo β d W a :=
  or_intro_r.trans or_intro_r

theorem wpClo_mono_fupdLe {β' : Bound I} {d' : Label I B GF U → IProp I B GF}
    (hfupd : ∀ (E₁ E₂ : NSet Name) (P : IProp I B GF), fupd β d E₁ E₂ P ⊢ fupd β' d' E₁ E₂ P)
    (a : Conf (IProp I B GF) Expr Val) : wpClo β d W a ⊢ wpClo β' d' W a := by
  obtain ⟨E₀, e₀, Φ₀⟩ := a
  refine or_mono .rfl (or_mono ?_ (hfupd _ _ _))
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (sep_mono_right
    (forall_mono fun _ => wand_mono_right (hfupd _ _ _)))

end closure

/-! ## Generalized parameterized coinduction of the step -/

section gupaco

variable {W : Conf (IProp I B GF) Expr Val → IProp I B GF}

theorem le_gupaco_apply (a : Conf (IProp I B GF) Expr Val) :
    W a ⊢ Lattice.gupaco (wpStep β d J) (wpClo β d) W a :=
  Lattice.gpaco_base (r := W) a

theorem wpStep_le_gupaco_apply (a : Conf (IProp I B GF) Expr Val) :
    wpStep β d J W a ⊢ Lattice.gupaco (wpStep β d J) (wpClo β d) W a :=
  Std.le_trans (wpStep_monotone Lattice.gpaco_base) (Lattice.gpaco_step wpStep_monotone) a

theorem wpClo_gupaco_apply (a : Conf (IProp I B GF) Expr Val) :
    wpClo β d (Lattice.gupaco (wpStep β d J) (wpClo β d) W) a ⊢
      Lattice.gupaco (wpStep β d J) (wpClo β d) W a :=
  Lattice.clo_gpaco_le wpClo_monotone a

end gupaco

/-! ## Weak compatibility -/

section compatible

variable {W : Conf (IProp I B GF) Expr Val → IProp I B GF}

theorem fupdClo_wpStep (a : Conf (IProp I B GF) Expr Val) :
    fupdClo β d (wpStep β d J W) a ⊢
      wpStep β d J (Lattice.gupaco (wpStep β d J) (wpClo β d) W) a := by
  obtain ⟨E, e, Φ⟩ := a
  refine Entails.trans ?_
    (wpStep_monotone (fun a => le_gupaco_apply (β := β) (d := d) (J := J) (W := W) a) (E, e, Φ))
  exact fupd_trans

theorem bindClo_wpStep (a : Conf (IProp I B GF) Expr Val) :
    bindClo (wpStep β d J W) a ⊢
      wpStep β d J (Lattice.gupaco (wpStep β d J) (wpClo β d) W) a := by
  obtain ⟨E, e', Φ⟩ := a
  rw [bindClo_eq]
  iintro ⟨%ctx, %e, %Ψ, %h, H, HK⟩
  obtain ⟨hctx, rfl⟩ := h
  haveI := hctx
  cases h : toVal e with
  | none =>
    -- A configuration of `W` under the context, with the continuation, is in bind.
    have hB : ∀ e₁, iprop(W (E, e₁, Ψ) ∗ ∀ v, Ψ v -∗ wpStep β d J W (E, ctx (ofVal v), Φ)) ⊢
        Lattice.gupaco (wpStep β d J) (wpClo β d) W (E, ctx e₁, Φ) := fun e₁ => by
      iintro ⟨H, HK⟩
      iapply wpClo_gupaco_apply
      iapply bindClo_wpClo
      iapply bindClo_intro ctx (Ψ := Ψ)
      isplitl [H]
      · iapply le_gupaco_apply $$ H
      · iintro %v HΨ
        iapply wpStep_le_gupaco_apply
        iapply HK $$ HΨ
    iapply wpStep_bind ctx h subset_refl hB le_gupaco_apply
    iframe H HK
  | some v =>
    -- At a value, the continuation takes the step.
    obtain rfl := coe_of_toVal_eq_some h
    rw [wpStep_eq (W := Lattice.gupaco (wpStep β d J) (wpClo β d) W)]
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
      iapply CallSpec.call_not_value $$ H

theorem weakenClo_wpStep (a : Conf (IProp I B GF) Expr Val) :
    weakenClo β d (wpStep β d J W) a ⊢
      wpStep β d J (Lattice.gupaco (wpStep β d J) (wpClo β d) W) a := by
  obtain ⟨E, e, Φ⟩ := a
  refine exists_elim fun E' => exists_elim fun Ψ => pure_elim _ sep_elim_left fun hE =>
    sep_elim_right.trans (wpStep_weaken hE (fun _ => ?_) le_gupaco_apply)
  -- A configuration of `W` at the smaller mask, with the weakening, is in weakening.
  exact (sep_mono_left (le_gupaco_apply _)).trans <| (weakenClo_intro hE).trans <|
    (weakenClo_wpClo _).trans (wpClo_gupaco_apply _)

/-- The closure of the weakest precondition is weakly compatible with its step. -/
theorem wpClo_wcompatible : Lattice.WCompatible (wpStep β d J) (wpClo β d) :=
  ⟨wpClo_monotone, fun _ a =>
    or_elim (bindClo_wpStep a) (or_elim (weakenClo_wpStep a) (fupdClo_wpStep a))⟩

end compatible

end NoStepIndex

end
