module

public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre

/-! # Total correctness

The weakest precondition `pwp`, a greatest fixed point, proves safety; `twp` proves termination
too. `twp β d E e Φ`, the least fixed point of the step functional `wpPre β d` in the lattice of
families (`Lattice.lfp`): the weakest precondition for total correctness, proved by Knaster–Tarski
induction (`twp_ind`) where Iris uses Löb induction. It has the rules of a fixed point, bind and
consequence, and is a weakest precondition against every call specification at all hypotheses
(`twp_gwp`). Its adequacy is in `ProgramLogic/WeakestPre/TotalAdequacy.lean`. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]

variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}

/-! ## The least fixed point -/

/-- The weakest precondition for total correctness (the `t` of `twp`) under the bound `β` at the
decoder `d`: the least fixed point of the step functional. -/
def twp (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF) (E : NSet Name)
    (e : Expr)
    (Φ : Val → iProp B GF) : iProp B GF :=
  Lattice.lfp (wpPre β d) (E, e, Φ)

/-- `twp` as a family of configurations. -/
abbrev twpConf (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF) :
    Conf B GF Expr Val → iProp B GF :=
  fun a => twp β d a.1 a.2.1 a.2.2

section twp

variable {E E₁ E₂ : NSet Name} {e : Expr} {v : Val} {Φ : Val → iProp B GF}

theorem twp_unfold (a : Conf B GF Expr Val) :
    twpConf β d a ⊣⊢ wpPre β d (twpConf β d) a :=
  .of_eq (congrFun (Lattice.lfp_unfold wpPre_monotone) a)

/-- Induction: `twp` is below every pre-fixed point of the step functional. -/
theorem twp_ind {X : Conf B GF Expr Val → iProp B GF}
    (h : ∀ a, wpPre β d X a ⊢ X a) : twp β d E e Φ ⊢ X (E, e, Φ) :=
  Lattice.lfp_ind (F := wpPre β d) h _

/-- Strong induction: the induction hypothesis comes with `twp` itself. -/
theorem twp_ind_strong {X : Conf B GF Expr Val → iProp B GF}
    (h : ∀ a, wpPre β d (fun a => iprop(X a ∧ twpConf β d a)) a ⊢ X a) :
    twp β d E e Φ ⊢ X (E, e, Φ) :=
  Lattice.lfp_ind_strong (x := X) wpPre_monotone (by rw [Lattice.pi_inf_eq]; exact h) _

theorem twp_of_toVal_some (h : toVal e = some v) : twp β d E e Φ ⊣⊢ fupd β d E E (Φ v) :=
  wpPre_fp_of_toVal_some twp_unfold h

theorem twp_value_fupd : twp β d E (ofVal v : Expr) Φ ⊣⊢ fupd β d E E (Φ v) :=
  wpPre_fp_value twp_unfold

theorem twp_value : Φ v ⊢ twp β d E (ofVal v : Expr) Φ :=
  fupd_intro.trans twp_value_fupd.2

theorem fupd_twp : fupd β d E E (twp β d E e Φ) ⊢ twp β d E e Φ :=
  wpPre_fp_fupd twp_unfold

theorem twp_atomic [hatomic : Atomic (State := State) .WeaklyAtomic e] :
    fupd β d E₁ E₂ (twp β d E₂ e fun v => fupd β d E₂ E₁ (Φ v)) ⊢ twp β d E₁ e Φ :=
  wpPre_fp_atomic twp_unfold

end twp

/-! ## Proof-mode instances -/

section twpProofMode

variable {E E₁ E₂ : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

/-- `imod` on a masked update with an unchanged mask in a `twp` goal at that mask. -/
instance (priority := high) elimModal_fupd_twp (p : Bool) (io : InOut) (P : iProp B GF) :
    ElimModal True p io false (fupd β d E E P) P (twp β d E e Φ) (twp β d E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_twp

/-- `imod` on a basic update in a `twp` goal. -/
instance elimModal_bupd_twp (p : Bool) (io : InOut) (P : iProp B GF) :
    ElimModal True p io false iprop(|==> P) P (twp β d E e Φ) (twp β d E e Φ) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_twp

/-- `imod` on a mask-changing masked update in a `twp` goal of an atomic expression. -/
instance elimModal_fupd_twp_atomic (p : Bool) (io : InOut) (P : iProp B GF) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (fupd β d E₁ E₂ P) P
      (twp β d E₁ e Φ) (twp β d E₂ e fun v => fupd β d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans (twp_atomic (hatomic := h))

/-- `ihave` and `ispecialize` with a `>` pattern in a `twp` goal. -/
instance addModal_fupd_twp (P : iProp B GF) : AddModal (fupd β d E E P) P (twp β d E e Φ) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_twp

end twpProofMode

/-! ## Rules by induction -/

section twpInd

variable {E E₁ E₂ : NSet Name} {e : Expr} {Φ Ψ : Val → iProp B GF}

theorem twp_strong_mono (hE : E₁ ⊆ E₂) :
    twp β d E₁ e Φ ∗ (∀ v, Φ v -∗ fupd β d E₂ E₂ (Ψ v)) ⊢ twp β d E₂ e Ψ := by
  have key : twp β d E₁ e Φ ⊢ iprop(∀ E₂ Ψ (_ : E₁ ⊆ E₂),
      (∀ v, Φ v -∗ fupd β d E₂ E₂ (Ψ v)) -∗ twp β d E₂ e Ψ) := by
    refine twp_ind_strong (X := fun (a : Conf B GF Expr Val) =>
      iprop(∀ E₂ (Ψ : Val → iProp B GF) (_ : a.1 ⊆ E₂),
        (∀ v, a.2.2 v -∗ fupd β d E₂ E₂ (Ψ v)) -∗ twp β d E₂ a.2.1 Ψ)) ?_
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

theorem twp_mono (h : ∀ v, Φ v ⊢ Ψ v) : twp β d E e Φ ⊢ twp β d E e Ψ := by
  iintro Hwp
  iapply twp_strong_mono subset_refl
  iframe Hwp
  iintro %v HΦ
  imodintro
  iapply h $$ HΦ

theorem twp_wand : twp β d E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ twp β d E e Ψ := by
  iintro ⟨Hwp, H⟩
  iapply twp_strong_mono subset_refl
  iframe Hwp
  iintro %v HΦ
  imodintro
  iapply H $$ HΦ

theorem twp_bind (ctx : Expr → Expr) [Context ctx] :
    twp β d E e (fun v => twp β d E (ctx (ofVal v)) Φ) ⊢ twp β d E (ctx e) Φ := by
  have key : ∀ {Ψ : Val → iProp B GF}, twp β d E e Ψ ⊢ iprop(∀ Φ,
      (∀ v, Ψ v -∗ twp β d E (ctx (ofVal v)) Φ) -∗ twp β d E (ctx e) Φ) := by
    intro Ψ
    refine twp_ind_strong (X := fun (a : Conf B GF Expr Val) =>
      iprop(∀ (Φ : Val → iProp B GF),
        (∀ v, a.2.2 v -∗ twp β d a.1 (ctx (ofVal v)) Φ) -∗ twp β d a.1 (ctx a.2.1) Φ)) ?_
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
      refine wpPre_bind ctx (fun _ _ _ => .rfl) h subset_refl (fun _ => ?_)
        fun _ _ => and_elim_r
      iintro ⟨⟨H, -⟩, HK⟩
      iapply H $$ %Φ HK
  iintro H
  ihave H := key $$ H
  iapply H
  iintro %v H'
  iexact H'

theorem twp_fupd : twp β d E e (fun v => fupd β d E E (Φ v)) ⊢ twp β d E e Φ := by
  iintro Hwp
  iapply twp_strong_mono subset_refl
  iframe Hwp
  iintro %v HΦ
  iexact HΦ

/-- `iinv` in a `twp` goal at an atomic expression: an accessor from `E₁` to `E₂` (an invariant)
is opened around the expression, as by Iris-Lean's atomic instance of `ElimAcc`
(`Iris/ProgramLogic/WeakestPre.lean`). The goal becomes `twp` at `E₂`, whose postcondition gives
back the accessor's `β' x` (and its `mγ x`). At an accessor with one mask,
`elimAcc_twp_nonatomic` is tried first. -/
instance (priority := low) elimAcc_twp_atomic {X : Type} (α β' : X → iProp B GF)
    (mγ : X → Option (iProp B GF)) :
    ElimAcc (Atomic (State := State) .WeaklyAtomic e) (fupd β d E₁ E₂) (fupd β d E₂ E₁) α β' mγ
      (twp β d E₁ e Φ)
      (fun x => twp β d E₂ e fun v => fupd β d E₂ E₂ iprop(β' x ∗ (mγ x -∗? Φ v))) where
  elim_acc h := elimAcc_of_wp (twp β d E₂ e) (twp_atomic (hatomic := h)) fun _ _ => twp_wand

/-- `iinv` in a `twp` goal at any expression, with an accessor whose two masks are the goal's, as
Iris-Lean's `elimAcc_wp_nonatomic`: the postcondition gives back the accessor's `β' x` (and its
`mγ x`). -/
instance elimAcc_twp_nonatomic {X : Type} (α β' : X → iProp B GF)
    (mγ : X → Option (iProp B GF)) :
    ElimAcc True (fupd β d E E) (fupd β d E E) α β' mγ (twp β d E e Φ)
      (fun x => twp β d E e fun v => fupd β d E E iprop(β' x ∗ (mγ x -∗? Φ v))) where
  elim_acc _ := elimAcc_of_wp (twp β d E e) ((fupd_mono twp_fupd).trans fupd_twp)
    fun _ _ => twp_wand

end twpInd

/-! ## Total and partial correctness -/

section twpGwp

variable {J : CallSpec B GF Expr Val} {r g : Conf B GF Expr Val → iProp B GF}
  {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

/-- Total correctness gives the weakest precondition against any call specification, at any
hypotheses. -/
theorem twp_gwp : twp β d E e Φ ⊢ gwp β d J r g E e Φ :=
  twp_ind (X := gwpConf β d J r g) wpPre_gwp_fold

end twpGwp

end NoStepIndex

end
