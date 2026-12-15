import NoStepIndex.ProgramLogic.Judgment.CallSpec
import NoStepIndex.ProgramLogic.Coinduction.GPaco

/-! # One step and the closure

One step of the weakest precondition against an interface, a call specification `J`
(`wpStep S d J`): after a masked update, a step of the program (the step functional `wpPre S d`,
`ProgramLogic/Judgment/Core.lean`) or a call of `J` (`CallSpec.call`,
`ProgramLogic/Judgment/CallSpec.lean`). The weakest precondition
(`ProgramLogic/Judgment/Judgment.lean`) is generalized parameterized coinduction of this step up
to the closure `wpClo S d`, the join of bind (`bindClo`), the weakening of the mask and of the
postcondition (`weakenClo`) and a masked update in front (`fupdClo`); the closure does not depend
on the interface.

Bind and weakening move under one step (`wpStep_bind`, `wpStep_weaken`): under a step of the
program (`wpPre_bind`) and under a call (`CallSpec.call_bind`), with the same hypotheses. So the
closure is weakly compatible with the step (`wpClo_wcompatible`), which makes the weakest
precondition at the empty hypotheses the greatest fixed point of the step (`pwp_eq_gfp`). -/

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
step functional `wpPre S d`) into the family `W`, or a call of `J` whose continuation is in
`W`. -/
def wpStep (S : NSet Nm) (d : K → PROP) (J : CallSpec PROP Nm Expr Val)
    (W : NSet Nm × Expr × (Val → PROP) → PROP) : NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J.call W (E, e, Φ))

variable {S : NSet Nm} {d : K → PROP} {J : CallSpec PROP Nm Expr Val}

section wpStep

variable {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- One step of the weakest precondition, at a configuration. -/
theorem wpStep_eq :
    wpStep S d J W (E, e, Φ) = fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J.call W (E, e, Φ)) :=
  rfl

omit [BIAffine PROP] in
/-- One step of the weakest precondition, unfolded. -/
theorem wpStep_elim :
    wpStep S d J W (E, e, Φ) ⊢ fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J.call W (E, e, Φ)) :=
  .rfl

omit [BIAffine PROP] in
/-- `wpStep` is monotone. -/
theorem wpStep_monotone : Lattice.Monotone (wpStep (Expr := Expr) S d J) := by
  rintro X Y h ⟨E, e, Φ⟩
  exact fupd_mono (or_mono (wpPre_monotone h _) (J.call_monotone h _))

omit [BIAffine PROP] in
/-- A step of the program is one step of the weakest precondition. -/
theorem wpPre_wpStep : wpPre S d W (E, e, Φ) ⊢ wpStep S d J W (E, e, Φ) :=
  or_intro_l.trans fupd_intro

omit [BIAffine PROP] in
/-- A call of the interface is one step of the weakest precondition. -/
theorem call_wpStep : J.call W (E, e, Φ) ⊢ wpStep S d J W (E, e, Φ) :=
  or_intro_r.trans fupd_intro

omit [BIAffine PROP] in
/-- One step against the empty interface is a step of the program, after a masked update: the
empty interface has no call (`CallSpec.empty_call`). -/
theorem wpStep_empty :
    wpStep S d ∅ W (E, e, Φ) ⊣⊢ fupd S d E E (wpPre S d W (E, e, Φ)) :=
  ⟨fupd_mono (or_elim .rfl ((CallSpec.empty_call _).trans false_elim)), fupd_mono or_intro_l⟩

omit [BIAffine PROP] in
/-- One step against an interface is one step against every larger interface. -/
theorem wpStep_mono_iface {J' : CallSpec PROP Nm Expr Val} (h : J ≤ J')
    (a : NSet Nm × Expr × (Val → PROP)) : wpStep S d J W a ⊢ wpStep S d J' W a := by
  obtain ⟨E, e, Φ⟩ := a
  exact fupd_mono (or_mono .rfl (CallSpec.call_le h _))

/-- **One step under an evaluation context, at a larger mask, with a frame.** One step of an
expression `e` that is not a value, together with a frame `F`, is one step of `ctx e` at every
larger mask `E'`, into a larger family `W'` (`hmono`), as long as every continuation with the
frame is carried to the continuation in the context at `E'` (`hW`): `wpPre_bind` for a step of the
program, `CallSpec.call_bind` for a call. -/
theorem wpStep_bind (ctx : Expr → Expr) [Context ctx] {E' : NSet Nm}
    {W' : NSet Nm × Expr × (Val → PROP) → PROP} {Ψ : Val → PROP} {F : PROP} (he : toVal e = none)
    (hE : NSet.Subset E E') (hW : ∀ e₂, W (E, e₂, Ψ) ∗ F ⊢ W' (E', ctx e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    wpStep S d J W (E, e, Ψ) ∗ F ⊢ wpStep S d J W' (E', ctx e, Φ) := by
  rw [wpStep_eq, wpStep_eq]
  iintro ⟨H, HF⟩
  imod fupd_mask_mono hE $$ H with H
  imodintro
  icases H with (H | H)
  · ileft
    iapply wpPre_bind ctx (fun _ _ _ => .rfl) he hE hW fun _ _ => hmono _
    isplitl [H]
    · iexact H
    · iexact HF
  · iright
    iapply J.call_bind ctx hE hW hmono
    isplitl [H]
    · iexact H
    · iexact HF

/-- **Weakening of one step**: one step at the mask `E` and the postcondition `Ψ`, with a wand
from `Ψ` to `Φ` through a masked update at `E`, is one step at every larger mask `E'` and `Φ`,
into a larger family `W'` (`hmono`), as long as every continuation with the wand is carried to
the continuation at `E'` and `Φ` (`hW`; for the weakest precondition, `gwp_weaken`). At a value it
is the wand; otherwise `wpStep_bind` at the empty context. -/
theorem wpStep_weaken {E' : NSet Nm} {W' : NSet Nm × Expr × (Val → PROP) → PROP}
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

/-- **Monotonicity of one step in its world**, its interface, its mask and its postcondition: the
domain and the decoder may change as long as every masked update of the first is one of the
second (`hfupd`), the interface may grow (`hJ`), the mask may grow (`hE`) and the postcondition
may be weakened (`hΦ`), and the family may change as long as the continuation (`hW`, at the old
and the new mask and postcondition), the forked threads (`hfork`, at the old and the new domain)
and the family that a call specification mentions (`hmono`) are carried over. -/
theorem wpStep_mono_world_post {S' : NSet Nm} {d' : K → PROP} {J' : CallSpec PROP Nm Expr Val}
    {W' : NSet Nm × Expr × (Val → PROP) → PROP} {E' : NSet Nm} {Φ' : Val → PROP}
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hJ : J ≤ J') (hE : NSet.Subset E E') (hΦ : ∀ v, Φ v ⊢ Φ' v)
    (hW : ∀ e, W (E, e, Φ) ⊢ W' (E', e, Φ')) (hfork : ∀ e Φ, W (S, e, Φ) ⊢ W' (S', e, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    wpStep S d J W (E, e, Φ) ⊢ wpStep S' d' J' W' (E', e, Φ') :=
  (hfupd _ _ _).trans <| (fupd_mask_mono hE).trans <| fupd_mono <|
    or_mono (wpPre_mono_world_post hfupd hE hΦ hW hfork) <| (CallSpec.call_le hJ _).trans <|
      sep_emp.2.trans <| J'.call_bind (fun e => e) hE (fun e => sep_emp.1.trans (hW e)) hmono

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
theorem bindClo_monotone :
    Lattice.Monotone (bindClo (PROP := PROP) (Nm := Nm) (Expr := Expr) (Val := Val)) := by
  rintro W W' h ⟨E, e', Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    sep_mono_right (sep_mono (h _) (forall_mono fun _ => wand_mono_right (h _)))

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- Weakening is monotone. -/
theorem weakenClo_monotone : Lattice.Monotone (weakenClo (Expr := Expr) (Val := Val) S d) := by
  rintro W W' h ⟨E, e, Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (sep_mono_left (h _))

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- A masked update in front is monotone. -/
theorem fupdClo_monotone : Lattice.Monotone (fupdClo (Expr := Expr) (Val := Val) S d) := by
  rintro W W' h ⟨E, e, Φ⟩
  exact fupd_mono (h _)

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- The closure is monotone. -/
theorem wpClo_monotone : Lattice.Monotone (wpClo (Expr := Expr) (Val := Val) S d) :=
  fun _ _ h a =>
    or_mono (bindClo_monotone h a) (or_mono (weakenClo_monotone h a) (fupdClo_monotone h a))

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
/-- A family is below its closure `gupaco`. -/
theorem le_gupaco_apply (a : NSet Nm × Expr × (Val → PROP)) :
    W a ⊢ Lattice.gupaco (wpStep S d J) (wpClo S d) W a :=
  Lattice.gpaco_base (r := W) a

omit [BIAffine PROP] in
/-- A step into a family is in its closure `gupaco`. -/
theorem wpStep_le_gupaco_apply (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S d J W a ⊢ Lattice.gupaco (wpStep S d J) (wpClo S d) W a :=
  Lattice.le_trans (wpStep_monotone Lattice.gpaco_base) (Lattice.gpaco_step wpStep_monotone) a

omit [BIAffine PROP] in
/-- `gupaco` is closed under the closure. -/
theorem wpClo_gupaco_apply (a : NSet Nm × Expr × (Val → PROP)) :
    wpClo S d (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a ⊢
      Lattice.gupaco (wpStep S d J) (wpClo S d) W a :=
  Lattice.clo_gpaco_le wpClo_monotone a

end gupaco

/-! ## Weak compatibility

The closure commutes with one step up to `gupaco`: bind and weakening move under one step
(`wpStep_bind`, `wpStep_weaken`), by the evaluation context and the mask of the step. -/

section compatible

variable {W : NSet Nm × Expr × (Val → PROP) → PROP}

omit [BIAffine PROP] in
/-- A masked update in front of one step is one step. -/
theorem fupdClo_wpStep (a : NSet Nm × Expr × (Val → PROP)) :
    fupdClo S d (wpStep S d J W) a ⊢
      wpStep S d J (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a := by
  obtain ⟨E, e, Φ⟩ := a
  refine Entails.trans ?_
    (wpStep_monotone (fun a => le_gupaco_apply (S := S) (d := d) (J := J) (W := W) a) (E, e, Φ))
  exact fupd_trans

/-- Bind of one step is one step into bind. -/
theorem bindClo_wpStep (a : NSet Nm × Expr × (Val → PROP)) :
    bindClo (wpStep S d J W) a ⊢
      wpStep S d J (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a := by
  obtain ⟨E, e', Φ⟩ := a
  dsimp only [bindClo]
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

/-- Weakening of one step is one step into weakening. -/
theorem weakenClo_wpStep (a : NSet Nm × Expr × (Val → PROP)) :
    weakenClo S d (wpStep S d J W) a ⊢
      wpStep S d J (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a := by
  obtain ⟨E, e, Φ⟩ := a
  refine exists_elim fun E' => exists_elim fun Ψ => pure_elim _ sep_elim_left fun hE =>
    sep_elim_right.trans (wpStep_weaken hE (fun _ => ?_) le_gupaco_apply)
  -- A configuration of `W` at the smaller mask, with the weakening, is in weakening.
  exact (sep_mono_left (le_gupaco_apply _)).trans <| (weakenClo_intro hE).trans <|
    (weakenClo_wpClo _).trans (wpClo_gupaco_apply _)

/-- **Weak compatibility**: the closure of the weakest precondition is weakly compatible with its
step. -/
theorem wpClo_wcompatible : Lattice.WCompatible (wpStep S d J) (wpClo S d) :=
  ⟨wpClo_monotone, fun _ a =>
    or_elim (bindClo_wpStep a) (or_elim (weakenClo_wpStep a) (fupdClo_wpStep a))⟩

end compatible

end NoStepIndex
