module

public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre

/-! # Total correctness

The weakest precondition `pwp`, a greatest fixed point, proves safety; `twp` proves termination
too. `twp S d E e Φ`, the least fixed point of the step functional `wpPre S d` in the lattice of
families (`Lattice.lfp`): the weakest precondition for total correctness, proved by Knaster–Tarski
induction (`twp_ind`) where Iris uses Löb induction. It has the rules of a fixed point, bind and
consequence, and is a weakest precondition against every call specification at all hypotheses
(`twp_gwp`). Its adequacy is in `ProgramLogic/WeakestPre/TotalAdequacy.lean`. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

variable {S : NSet Nm} {d : K → PROP}

/-! ## The least fixed point -/

/-- The weakest precondition for total correctness (the `t` of `twp`) over the domain `S` at the
decoder `d`: the least fixed point of the step functional. -/
def twp (S : NSet Nm) (d : K → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) : PROP :=
  Lattice.lfp (wpPre S d) (E, e, Φ)

/-- `twp` as a family of configurations. -/
abbrev twpConf (S : NSet Nm) (d : K → PROP) : Conf PROP Nm Expr Val → PROP :=
  fun a => twp S d a.1 a.2.1 a.2.2

section twp

variable {E E₁ E₂ : NSet Nm} {e : Expr} {v : Val} {Φ : Val → PROP}

theorem twp_unfold (a : Conf PROP Nm Expr Val) :
    twpConf S d a ⊣⊢ wpPre S d (twpConf S d) a :=
  .of_eq (congrFun (Lattice.lfp_unfold wpPre_monotone) a)

/-- Induction: `twp` is below every pre-fixed point of the step functional. -/
theorem twp_ind {X : Conf PROP Nm Expr Val → PROP}
    (h : ∀ a, wpPre S d X a ⊢ X a) : twp S d E e Φ ⊢ X (E, e, Φ) :=
  Lattice.lfp_ind (F := wpPre S d) h _

/-- Strong induction: the induction hypothesis comes with `twp` itself. -/
theorem twp_ind_strong {X : Conf PROP Nm Expr Val → PROP}
    (h : ∀ a, wpPre S d (fun a => iprop(X a ∧ twpConf S d a)) a ⊢ X a) :
    twp S d E e Φ ⊢ X (E, e, Φ) :=
  Lattice.lfp_ind_strong (x := X) wpPre_monotone (by rw [Lattice.pi_inf_eq]; exact h) _

theorem twp_of_toVal_some (h : toVal e = some v) : twp S d E e Φ ⊣⊢ fupd S d E E (Φ v) :=
  wpPre_fp_of_toVal_some twp_unfold h

theorem twp_value_fupd : twp S d E (ofVal v : Expr) Φ ⊣⊢ fupd S d E E (Φ v) :=
  wpPre_fp_value twp_unfold

theorem twp_value : Φ v ⊢ twp S d E (ofVal v : Expr) Φ :=
  fupd_intro.trans twp_value_fupd.2

variable [BIAffine PROP]

theorem fupd_twp : fupd S d E E (twp S d E e Φ) ⊢ twp S d E e Φ :=
  wpPre_fp_fupd twp_unfold

theorem twp_atomic [Atomic (State := State) .WeaklyAtomic e] :
    fupd S d E₁ E₂ (twp S d E₂ e fun v => fupd S d E₂ E₁ (Φ v)) ⊢ twp S d E₁ e Φ :=
  wpPre_fp_atomic twp_unfold

end twp

/-! ## Proof-mode instances -/

section twpProofMode

variable [BIAffine PROP] {E E₁ E₂ : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- `imod` on a masked update with an unchanged mask in a `twp` goal at that mask. -/
instance (priority := high) elimModal_fupd_twp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false (fupd S d E E P) P (twp S d E e Φ) (twp S d E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_twp

/-- `imod` on a basic update in a `twp` goal. -/
instance elimModal_bupd_twp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false iprop(|==> P) P (twp S d E e Φ) (twp S d E e Φ) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_twp

/-- `imod` on a mask-changing masked update in a `twp` goal of an atomic expression. -/
instance elimModal_fupd_twp_atomic (p : Bool) (io : InOut) (P : PROP) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (fupd S d E₁ E₂ P) P
      (twp S d E₁ e Φ) (twp S d E₂ e fun v => fupd S d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans (by haveI := h; exact twp_atomic)

/-- `ihave` and `ispecialize` with a `>` pattern in a `twp` goal. -/
instance addModal_fupd_twp (P : PROP) : AddModal (fupd S d E E P) P (twp S d E e Φ) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_twp

end twpProofMode

/-! ## Rules by induction -/

section twpInd

variable [BIAffine PROP] {E E₁ E₂ : NSet Nm} {e : Expr} {Φ Ψ : Val → PROP}

theorem twp_strong_mono (hE : NSet.Subset E₁ E₂) :
    twp S d E₁ e Φ ∗ (∀ v, Φ v -∗ fupd S d E₂ E₂ (Ψ v)) ⊢ twp S d E₂ e Ψ := by
  have key : twp S d E₁ e Φ ⊢ iprop(∀ E₂ Ψ (_ : NSet.Subset E₁ E₂),
      (∀ v, Φ v -∗ fupd S d E₂ E₂ (Ψ v)) -∗ twp S d E₂ e Ψ) := by
    refine twp_ind_strong (X := fun (a : Conf PROP Nm Expr Val) =>
      iprop(∀ E₂ (Ψ : Val → PROP) (_ : NSet.Subset a.1 E₂),
        (∀ v, a.2.2 v -∗ fupd S d E₂ E₂ (Ψ v)) -∗ twp S d E₂ a.2.1 Ψ)) ?_
    rintro ⟨E₁, e, Φ⟩
    cases h : toVal e with
    | some v =>
      rw [wpPre_of_toVal_some h]
      iintro H %E₂ %Ψ %hE HΦ
      iapply (twp_of_toVal_some h).2
      imod fupd_mask_mono hE $$ H with H
      iapply HΦ $$ H
    | none =>
      refine forall_intro fun E₂ => forall_intro fun Ψ => forall_intro fun hE => wand_intro <|
        Entails.trans ?_ (twp_unfold (E₂, e, Ψ)).2
      refine wpPre_bind (fun e => e) (fun _ _ _ => .rfl) h hE (fun _ => ?_) fun _ _ => and_elim_r
      iintro ⟨⟨H, -⟩, HΦ⟩
      iapply H $$ %E₂ %Ψ %hE HΦ
  iintro ⟨H, HΦ⟩
  ihave H := key $$ H
  iapply H $$ %E₂ %Ψ %hE HΦ

theorem twp_mono (h : ∀ v, Φ v ⊢ Ψ v) : twp S d E e Φ ⊢ twp S d E e Ψ := by
  iintro Hwp
  iapply twp_strong_mono (NSet.Subset.refl E)
  iframe Hwp
  iintro %v HΦ
  imodintro
  iapply h $$ HΦ

theorem twp_wand : twp S d E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ twp S d E e Ψ := by
  iintro ⟨Hwp, H⟩
  iapply twp_strong_mono (NSet.Subset.refl E)
  iframe Hwp
  iintro %v HΦ
  imodintro
  iapply H $$ HΦ

theorem twp_bind (ctx : Expr → Expr) [Context ctx] :
    twp S d E e (fun v => twp S d E (ctx (ofVal v)) Φ) ⊢ twp S d E (ctx e) Φ := by
  have key : ∀ {Ψ : Val → PROP}, twp S d E e Ψ ⊢ iprop(∀ Φ,
      (∀ v, Ψ v -∗ twp S d E (ctx (ofVal v)) Φ) -∗ twp S d E (ctx e) Φ) := by
    intro Ψ
    refine twp_ind_strong (X := fun (a : Conf PROP Nm Expr Val) =>
      iprop(∀ (Φ : Val → PROP),
        (∀ v, a.2.2 v -∗ twp S d a.1 (ctx (ofVal v)) Φ) -∗ twp S d a.1 (ctx a.2.1) Φ)) ?_
    rintro ⟨E, e, Ψ⟩
    cases h : toVal e with
    | some v =>
      rw [wpPre_of_toVal_some h]
      obtain rfl := coe_of_toVal_eq_some h
      iintro H %Φ HK
      imod H
      iapply HK $$ H
    | none =>
      refine forall_intro fun Φ => wand_intro <| Entails.trans ?_ (twp_unfold (E, ctx e, Φ)).2
      refine wpPre_bind ctx (fun _ _ _ => .rfl) h (NSet.Subset.refl E) (fun _ => ?_)
        fun _ _ => and_elim_r
      iintro ⟨⟨H, -⟩, HK⟩
      iapply H $$ %Φ HK
  iintro H
  ihave H := key $$ H
  iapply H
  iintro %v H'
  iexact H'

end twpInd

/-! ## Total and partial correctness -/

section twpGwp

variable {J : CallSpec PROP Nm Expr Val} {r g : Conf PROP Nm Expr Val → PROP}
  {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- Total correctness gives the weakest precondition against any call specification, at any
hypotheses. -/
theorem twp_gwp : twp S d E e Φ ⊢ gwp S d J r g E e Φ :=
  twp_ind (X := gwpConf S d J r g) wpPre_gwp_fold

end twpGwp

end NoStepIndex

end
