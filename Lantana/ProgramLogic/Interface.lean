/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre
public import NoStepIndex.ProgramLogic.Coinduction.GPaco

/-! # `lWP` against an interface

An interface `J : lwp.Iface_gen Expr Val PROP` is a monotone operator on the families of `lWP`;
interfaces form a lattice (`∅`, `∪`, `≤`, and `lwp.Iface_gen.Sub` by instance search). The judgment
`lwpI s J r g = gpaco (preI s J) lwp.clo r g` steps by a step of the program or an operation of
`J`, up to the closure of `lWP`; `lwp.client s J = lwpI s J ⊥ ⊥` is client code against `J`.
Its rules are those of `lWP` that use only the base, a step and the closure, with coinduction
(`lwpI_cofix_indexed`). A client is proved with the port's rules and tactics at `lWP⟨X, X⟩`,
`X = lwpI s J r g` (`lwp_lwpI_self_apply`), and calls an operation by `lwp_base` and
`lwpI_op_apply`. **Linking** (`lwpI_link`, `gpaco_bot_sim` along `R ∗ ·`): client code against
`J` is client code against `J'` if every operation of `J` is implemented against `J'` by a
judgment whose guarded hypothesis is client code (`lwpI_link_union`, `lwpI_link_closed`,
`lwpI_of_lwp_guarded`, `lwp_run_client`).

**Only at the empty interface**, where `lwpI s ∅ r g` is `lWP⟨r, g⟩` (`lwpI_empty`), hold the
unfolding (`lwp_unfold`), the inversions at a value (`lwp_value_mupd'`), `lwp_coind_plain` and
adequacy: they need the closure to be weakly compatible with the step, and `lwp.clo` is not known
to be compatible with `pre' s ⊔ J.op` (a model update in front of a disjunction does not choose
the disjunct, and the custody of the state interpretation chooses it only after reading the
state). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)
open Iris.ProgramLogic.EvContext (fill)
open scoped NoStepIndex.Lattice

/-! ## Interfaces -/

/-- An interface: a monotone operator on the families of `lWP`. `J.op X (i, E, e, Φ)`: thread `i`
at the mask `E` running `e` with the postcondition `Φ` is at an operation of `J` whose
precondition holds and whose continuations are in `X`. -/
structure lwp.Iface_gen (Expr Val : Type) (PROP : Type _) [BI PROP] where
  /-- The operations. -/
  op : lwp.Hyp_gen Expr Val PROP → lwp.Hyp_gen Expr Val PROP
  /-- Monotone in the continuations. -/
  mono : Lattice.Monotone op

namespace lwp.Iface_gen

variable {Expr Val : Type} {PROP : Type _} [BI PROP]
  {J J' J₁ J₂ J₃ J₁' J₂' : lwp.Iface_gen Expr Val PROP}

/-- The empty interface: no operation. -/
instance : EmptyCollection (lwp.Iface_gen Expr Val PROP) :=
  ⟨⟨fun _ => ⊥, fun _ _ _ => Lattice.le_refl _⟩⟩

/-- The union of two interfaces. -/
instance : Union (lwp.Iface_gen Expr Val PROP) :=
  ⟨fun J₁ J₂ => ⟨fun X => J₁.op X ⊔ J₂.op X,
    fun _ _ h => Lattice.sup_le_sup (J₁.mono h) (J₂.mono h)⟩⟩

/-- `J ≤ J'`: every operation of `J` is one of `J'`. -/
instance : LE (lwp.Iface_gen Expr Val PROP) := ⟨fun J J' => ∀ X, J.op X ≤ J'.op X⟩

@[simp] theorem op_mk (op : lwp.Hyp_gen Expr Val PROP → lwp.Hyp_gen Expr Val PROP)
    (h : Lattice.Monotone op) : (⟨op, h⟩ : lwp.Iface_gen Expr Val PROP).op = op := rfl

theorem empty_op (X : lwp.Hyp_gen Expr Val PROP) : (∅ : lwp.Iface_gen Expr Val PROP).op X = ⊥ := rfl

theorem union_op (J₁ J₂ : lwp.Iface_gen Expr Val PROP) (X : lwp.Hyp_gen Expr Val PROP) :
    (J₁ ∪ J₂).op X = J₁.op X ⊔ J₂.op X := rfl

theorem le_refl (J : lwp.Iface_gen Expr Val PROP) : J ≤ J :=
  fun _ => Lattice.le_refl _

theorem le_trans (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ J₃) : J₁ ≤ J₃ :=
  fun X => Lattice.le_trans (h₁ X) (h₂ X)

instance : Trans (α := lwp.Iface_gen Expr Val PROP) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩

theorem empty_le (J : lwp.Iface_gen Expr Val PROP) : (∅ : lwp.Iface_gen Expr Val PROP) ≤ J :=
  fun _ => Lattice.bot_le _

theorem le_union_left (J₁ J₂ : lwp.Iface_gen Expr Val PROP) : J₁ ≤ J₁ ∪ J₂ :=
  fun _ => Lattice.le_sup_left

theorem le_union_right (J₁ J₂ : lwp.Iface_gen Expr Val PROP) : J₂ ≤ J₁ ∪ J₂ :=
  fun _ => Lattice.le_sup_right

theorem union_le (h₁ : J₁ ≤ J) (h₂ : J₂ ≤ J) : J₁ ∪ J₂ ≤ J :=
  fun X => Lattice.sup_le (h₁ X) (h₂ X)

theorem union_mono (h₁ : J₁ ≤ J₁') (h₂ : J₂ ≤ J₂') : J₁ ∪ J₂ ≤ J₁' ∪ J₂' :=
  union_le (le_trans h₁ (le_union_left _ _)) (le_trans h₂ (le_union_right _ _))

/-- `J` is contained in `J'`, found by instance search in a tree of unions: reflexivity, either
side of a union, a union of contained interfaces, and the empty interface. -/
class Sub (J J' : lwp.Iface_gen Expr Val PROP) : Prop where
  /-- The containment. -/
  le : J ≤ J'

namespace Sub

instance refl (J : lwp.Iface_gen Expr Val PROP) : Sub J J := ⟨le_refl J⟩

instance left [h : Sub J J₁] : Sub J (J₁ ∪ J₂) := ⟨le_trans h.le (le_union_left _ _)⟩

instance right [h : Sub J J₂] : Sub J (J₁ ∪ J₂) := ⟨le_trans h.le (le_union_right _ _)⟩

instance union [h₁ : Sub J₁ J] [h₂ : Sub J₂ J] : Sub (J₁ ∪ J₂) J := ⟨union_le h₁.le h₂.le⟩

instance (priority := low) ofEmpty (J : lwp.Iface_gen Expr Val PROP) : Sub ∅ J := ⟨empty_le J⟩

end Sub

end lwp.Iface_gen

section Lwp

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]

namespace lwp.Internal

/-- The step against the interface `J`: a step of the program or an operation of `J`. -/
def preI (s : Stuckness) (J : lwp.Iface_gen Expr Val PROP) (X : lwp.Hyp_gen Expr Val PROP) :
    lwp.Hyp_gen Expr Val PROP :=
  pre' s X ⊔ J.op X

theorem preI_mono (s : Stuckness) (J : lwp.Iface_gen Expr Val PROP) :
    Lattice.Monotone (preI (Expr := Expr) s J) :=
  fun _ _ h => Lattice.sup_le_sup (pre'_mono s h) (J.mono h)

theorem pre'_le_preI (s : Stuckness) (J : lwp.Iface_gen Expr Val PROP)
    (X : lwp.Hyp_gen Expr Val PROP) :
    pre' s X ≤ preI s J X :=
  Lattice.le_sup_left

theorem op_le_preI (s : Stuckness) (J : lwp.Iface_gen Expr Val PROP)
    (X : lwp.Hyp_gen Expr Val PROP) :
    J.op X ≤ preI s J X :=
  Lattice.le_sup_right

theorem preI_empty (s : Stuckness) :
    preI (Expr := Expr) s (∅ : lwp.Iface_gen Expr Val PROP) = pre' s :=
  funext fun _ => Lattice.sup_eq_left (Lattice.bot_le _)

end lwp.Internal

open lwp.Internal

/-- `lWP` against the interface `J`, with the hypotheses `r` (at once) and `g` (after a step),
as a family on the arguments `(i, E, e, Φ)`. -/
def lwpI (s : Stuckness) (J : lwp.Iface_gen Expr Val PROP) (r g : lwp.Hyp_gen Expr Val PROP) :
    lwp.Hyp_gen Expr Val PROP :=
  Lattice.gpaco (preI s J) lwp.clo r g

/-- Client code against `J`. -/
abbrev lwp.client (s : Stuckness) (J : lwp.Iface_gen Expr Val PROP) : lwp.Hyp_gen Expr Val PROP :=
  lwpI s J ⊥ ⊥

/-! ## The judgment against an interface -/

section Basic

variable {s s₁ s₂ : Stuckness} {J J' : lwp.Iface_gen Expr Val PROP}
  {r g r' g' : lwp.Hyp_gen Expr Val PROP}
  {i : ThreadId} {E E₁ E₂ : CoPset} {e : Expr} {Φ Ψ : Val → PROP} {P : PROP}

theorem lwpI_empty :
    lwpI s (∅ : lwp.Iface_gen Expr Val PROP) r g (i, E, e, Φ) = lWP⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  unfold lwpI
  rw [preI_empty]
  rfl

/-- `lWP⟨r, g⟩` gives `lwpI` against every interface. -/
theorem lwp_lwpI : lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lwpI s J r g (i, E, e, Φ) :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_mono (pre'_le_preI s J)) (i, E, e, Φ)

theorem lwpI_mono_iface (h : J ≤ J') : lwpI s J r g ≤ lwpI s J' r g :=
  Lattice.gpaco_mono fun X => Lattice.sup_le_sup_left (h X)

theorem lwpI_hyp_mono (hr : r ≤ r') (hg : g ≤ g') : lwpI s J r g ≤ lwpI s J r' g' :=
  Lattice.gpaco_monotone (preI_mono s J) hr hg

private theorem lwpI_base : r ≤ lwpI s J r g := Lattice.gpaco_base

private theorem lwpI_step : pre' s (lwpI s J g g) ≤ lwpI s J r g :=
  Lattice.le_trans (pre'_le_preI s J _) (Lattice.gpaco_step (preI_mono s J))

private theorem lwpI_op : J.op (lwpI s J g g) ≤ lwpI s J r g :=
  Lattice.le_trans (op_le_preI s J _) (Lattice.gpaco_step (preI_mono s J))

private theorem lwpI_clo : lwp.clo (lwpI s J r g) ≤ lwpI s J r g :=
  Lattice.clo_gpaco_le lwp.clo_monotone

/-- The hypothesis usable at once. -/
theorem lwpI_base_apply : r (i, E, e, Φ) ⊢ lwpI s J r g (i, E, e, Φ) :=
  Lattice.pi_le_iff_entails.1 lwpI_base (i, E, e, Φ)

/-- A step of the program, after which `g` is usable. -/
theorem lwpI_step_apply :
    lwp.pre s (fun i E e Φ => lwpI s J g g (i, E, e, Φ)) i E e Φ ⊢ lwpI s J r g (i, E, e, Φ) :=
  Lattice.pi_le_iff_entails.1 lwpI_step (i, E, e, Φ)

/-- **An operation of the interface**, after which `g` is usable. -/
theorem lwpI_op_apply : J.op (lwpI s J g g) (i, E, e, Φ) ⊢ lwpI s J r g (i, E, e, Φ) :=
  Lattice.pi_le_iff_entails.1 lwpI_op (i, E, e, Φ)

/-- An operation of an interface `J₀` contained in `J`, by instance search
(`lwp.Iface_gen.Sub`). -/
theorem lwpI_op_of_sub (J₀ : lwp.Iface_gen Expr Val PROP) [h : J₀.Sub J] :
    J₀.op (lwpI s J g g) (i, E, e, Φ) ⊢ lwpI s J r g (i, E, e, Φ) :=
  (Lattice.pi_le_iff_entails.1 (h.le _) (i, E, e, Φ)).trans lwpI_op_apply

/-- A part of the closure of `lWP` applied to the judgment is absorbed by it. -/
theorem lwpI_clo_apply {part : lwp.Hyp_gen Expr Val PROP → lwp.Hyp_gen Expr Val PROP}
    (hpart : ∀ X, part X ≤ lwp.clo X) (a : lwp.Internal.Args) :
    part (lwpI s J r g) a ⊢ lwpI s J r g a :=
  Lattice.pi_le_iff_entails.1 (Lattice.le_trans (hpart _) lwpI_clo) a

private theorem lwp_lwpI_self : Lattice.gupaco (pre' s) lwp.clo (lwpI s J r g) ≤ lwpI s J r g :=
  Lattice.le_trans (Lattice.gpaco_mono (pre'_le_preI s J))
    (Lattice.gpaco_gupaco (preI_mono s J) lwp.clo_monotone)

private theorem lwp_lwpI_gen :
    Lattice.gpaco (pre' s) lwp.clo (lwpI s J r g) (lwpI s J (g ⊔ r) (g ⊔ r)) ≤ lwpI s J r g :=
  Lattice.le_trans (Lattice.gpaco_mono (pre'_le_preI s J))
    (Lattice.gpaco_gpaco (preI_mono s J) lwp.clo_monotone)

/-- **`lWP` with the judgment against `J` as its hypothesis** (`gpaco_gupaco`): a client against
`J` is proved with the port's rules and tactics at `lWP⟨X, X⟩`, and an operation of `J` is used
by `lwp_base` and `lwpI_op_apply`. -/
theorem lwp_lwpI_self_apply :
    lWP⟨lwpI s J r g, lwpI s J r g⟩ e @ s; i; E {{ Φ }} ⊢ lwpI s J r g (i, E, e, Φ) :=
  Lattice.pi_le_iff_entails.1 lwp_lwpI_self (i, E, e, Φ)

/-- **The embedding with the guard kept** (`gpaco_gpaco`): after the first step of the port's
rules the goal is at `⟨g', g'⟩` for `g' = lwpI s J (g ⊔ r) (g ⊔ r)`, where `g` is usable at
once. -/
theorem lwp_lwpI_gen_apply :
    lWP⟨lwpI s J r g, lwpI s J (g ⊔ r) (g ⊔ r)⟩ e @ s; i; E {{ Φ }} ⊢ lwpI s J r g (i, E, e, Φ) :=
  Lattice.pi_le_iff_entails.1 lwp_lwpI_gen (i, E, e, Φ)

/-! ### Structural rules -/

theorem mupd_lwpI : (|={E}=>m lwpI s J r g (i, E, e, Φ)) ⊢ lwpI s J r g (i, E, e, Φ) :=
  lwpI_clo_apply (fun _ => lwp.mupdClo_le_clo) (i, E, e, Φ)

theorem fupd_lwpI : (|={E}=> lwpI s J r g (i, E, e, Φ)) ⊢ lwpI s J r g (i, E, e, Φ) :=
  (fupd_mupd E E _).trans mupd_lwpI

theorem lwpI_bind (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)] :
    lwpI s J r g (i, E, e, fun v => lwpI s J r g (i, E, fill K ((v : Val) : Expr), Φ)) ⊢
      lwpI s J r g (i, E, fill K e, Φ) :=
  (sep_emp.2.trans (sep_mono_right (forall_intro fun _ => wand_intro emp_sep.1))).trans <|
    (lwp.bindClo_intro K hK Std.LawfulSet.subset_refl).trans
      (lwpI_clo_apply (fun _ => lwp.bindClo_le_clo) (i, E, fill K e, Φ))

/-- Bind with a continuation at a smaller mask and a separate continuation wand. -/
theorem lwpI_bind_wand (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)]
    {E' : CoPset} (hE : E' ⊆ E) :
    lwpI s J r g (i, E', e, Ψ) ∗ (∀ v, Ψ v -∗ lwpI s J r g (i, E, fill K ((v : Val) : Expr), Φ)) ⊢
      lwpI s J r g (i, E, fill K e, Φ) :=
  (lwp.bindClo_intro K hK hE).trans
    (lwpI_clo_apply (fun _ => lwp.bindClo_le_clo) (i, E, fill K e, Φ))

theorem lwpI_strong_mono_mupd (hs : s₁ ≤ s₂) (hE : E₁ ⊆ E₂) :
    lwpI s₁ J r g (i, E₁, e, Φ) ⊢ (∀ v, Φ v ={E₂}=∗m Ψ v) -∗ lwpI s₂ J r g (i, E₂, e, Ψ) :=
  wand_intro <| (sep_mono_left (Lattice.pi_le_iff_entails.1
    (Lattice.gpaco_mono (F := preI s₁ J) (F' := preI s₂ J)
      fun X => Lattice.sup_le_sup_right (pre'_stuck_mono hs X)) (i, E₁, e, Φ))).trans <|
    (lwp.weakenClo_intro hE).trans
      (lwpI_clo_apply (fun _ => lwp.weakenClo_le_clo) (i, E₂, e, Ψ))

theorem lwpI_strong_mono (hs : s₁ ≤ s₂) (hE : E₁ ⊆ E₂) :
    lwpI s₁ J r g (i, E₁, e, Φ) ⊢ (∀ v, Φ v ={E₂}=∗ Ψ v) -∗ lwpI s₂ J r g (i, E₂, e, Ψ) := by
  iintro H HΦ
  iapply lwpI_strong_mono_mupd hs hE $$ H
  iintro %v Hv
  iapply fupd_mupd
  iapply HΦ $$ Hv

theorem lwpI_wand :
    lwpI s J r g (i, E, e, Φ) ⊢ (∀ v, Φ v -∗ Ψ v) -∗ lwpI s J r g (i, E, e, Ψ) := by
  iintro H HΦ
  iapply lwpI_strong_mono_mupd (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iapply mupd_intro
  iapply HΦ $$ Hv

theorem lwpI_mupd :
    lwpI s J r g (i, E, e, fun v => iprop(|={E}=>m Φ v)) ⊢ lwpI s J r g (i, E, e, Φ) := by
  iintro H
  iapply lwpI_strong_mono_mupd (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

theorem lwpI_fupd :
    lwpI s J r g (i, E, e, fun v => iprop(|={E}=> Φ v)) ⊢ lwpI s J r g (i, E, e, Φ) := by
  iintro H
  iapply lwpI_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

theorem lwpI_mask_mono (hE : E₁ ⊆ E₂) :
    lwpI s J r g (i, E₁, e, Φ) ⊢ lwpI s J r g (i, E₂, e, Φ) := by
  iintro H
  iapply lwpI_strong_mono_mupd (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v Hv
  iapply mupd_intro
  iexact Hv

theorem lwpI_mono (h : ∀ v, Φ v ⊢ Ψ v) :
    lwpI s J r g (i, E, e, Φ) ⊢ lwpI s J r g (i, E, e, Ψ) := by
  iintro H
  iapply lwpI_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply h $$ Hv

theorem lwpI_step_mupd (_ : toVal e = none) (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=>m |={E₂,E₁}=>m P) ∗
        lwpI s J r g (i, E₂, e, fun v => iprop(P -∗ |={E₁}=>m Φ v)) ⊢
      lwpI s J r g (i, E₁, e, Φ) := by
  iintro ⟨HP, H⟩
  iapply lwpI_strong_mono_mupd (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v H
  imod HP
  imod HP
  iapply H $$ HP

theorem lwpI_step_fupd (_ : toVal e = none) (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=> |={E₂,E₁}=> P) ∗ lwpI s J r g (i, E₂, e, fun v => iprop(P ={E₁}=∗ Φ v)) ⊢
      lwpI s J r g (i, E₁, e, Φ) := by
  iintro ⟨HP, H⟩
  iapply lwpI_strong_mono (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v H
  imod HP
  imod HP
  iapply H $$ HP

theorem lwpI_frame_left :
    P ∗ lwpI s J r g (i, E, e, Φ) ⊢ lwpI s J r g (i, E, e, fun v => iprop(P ∗ Φ v)) := by
  iintro ⟨HP, H⟩
  iapply lwpI_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iframe

theorem lwpI_frame_right :
    lwpI s J r g (i, E, e, Φ) ∗ P ⊢ lwpI s J r g (i, E, e, fun v => iprop(Φ v ∗ P)) := by
  iintro ⟨H, HP⟩
  iapply lwpI_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iframe

theorem lwpI_frame_step_left (he : toVal e = none) (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=> |={E₂,E₁}=> P) ∗ lwpI s J r g (i, E₂, e, Φ) ⊢
      lwpI s J r g (i, E₁, e, fun v => iprop(P ∗ Φ v)) := by
  iintro ⟨HP, H⟩
  iapply lwpI_step_fupd he hE
  isplitl [HP]
  · iexact HP
  iapply lwpI_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iintro HP
  imodintro
  iframe

theorem lwpI_frame_step_right (he : toVal e = none) (hE : E₂ ⊆ E₁) :
    lwpI s J r g (i, E₂, e, Φ) ∗ (|={E₁,E₂}=> |={E₂,E₁}=> P) ⊢
      lwpI s J r g (i, E₁, e, fun v => iprop(Φ v ∗ P)) := by
  iintro ⟨H, HP⟩
  iapply lwpI_mono (fun _ => sep_comm.mp)
  iapply lwpI_frame_step_left he hE
  iframe

theorem lwpI_frame_step_left' (he : toVal e = none) :
    P ∗ lwpI s J r g (i, E, e, Φ) ⊢ lwpI s J r g (i, E, e, fun v => iprop(P ∗ Φ v)) := by
  iintro ⟨HP, H⟩
  iapply lwpI_frame_step_left he Std.LawfulSet.subset_refl
  iframe

theorem lwpI_frame_step_right' (he : toVal e = none) :
    lwpI s J r g (i, E, e, Φ) ∗ P ⊢ lwpI s J r g (i, E, e, fun v => iprop(Φ v ∗ P)) := by
  iintro ⟨H, HP⟩
  iapply lwpI_frame_step_right he Std.LawfulSet.subset_refl
  iframe

theorem lwpI_wand_left :
    (∀ v, Φ v -∗ Ψ v) ∗ lwpI s J r g (i, E, e, Φ) ⊢ lwpI s J r g (i, E, e, Ψ) := by
  iintro ⟨HΦ, H⟩
  iapply lwpI_wand $$ H HΦ

theorem lwpI_wand_right :
    lwpI s J r g (i, E, e, Φ) ∗ (∀ v, Φ v -∗ Ψ v) ⊢ lwpI s J r g (i, E, e, Ψ) := by
  iintro ⟨H, HΦ⟩
  iapply lwpI_wand $$ H HΦ

theorem lwpI_frame_wand :
    P ⊢ lwpI s J r g (i, E, e, fun v => iprop(P -∗ Φ v)) -∗ lwpI s J r g (i, E, e, Φ) := by
  iintro HP H
  iapply lwpI_wand $$ H
  iintro %v HΦ
  iapply HΦ $$ HP

/-- Custody of the state interpretation (`lwp_stateInterp_mupd_gen`). -/
theorem lwpI_stateInterp_mupd_gen {E' : CoPset} (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E'}=>
        stateInterp σ es tp ∗ |={E',E}=>m lwpI s J r g (i, E, e, Φ)) ⊢
      lwpI s J r g (i, E, e, Φ) :=
  (lwp.stateInterpClo_intro (W := lwpI s J r g) he).trans
    (lwpI_clo_apply (fun _ => lwp.stateInterpClo_le_clo) (i, E, e, Φ))

/-- A value, at any hypotheses (the introduction direction; the inversion needs the unfolding). -/
theorem lwpI_value_mupd_intro_of_toVal {v : Val} (he : toVal e = some v) :
    (|={E}=>m Φ v) ⊢ lwpI s J r g (i, E, e, Φ) :=
  (BIBase.Entails.of_eq (lwp.pre_of_toVal_some he).symm).trans lwpI_step_apply

theorem lwpI_value' {v : Val} : Φ v ⊢ lwpI s J r g (i, E, (v : Expr), Φ) :=
  mupd_intro.trans (lwpI_value_mupd_intro_of_toVal (Iris.ProgramLogic.ToVal.toVal_coe v))

/-! ### Coinduction -/

/-- Coinduction (`Lattice.gpaco_cofix`): the family `l` satisfies `lwpI s J r g` if it satisfies
`lwpI s J r g'` at every `g'` above `g` and `l`. -/
theorem lwpI_cofix {l : lwp.Hyp_gen Expr Val PROP}
    (h : ∀ g' : lwp.Hyp_gen Expr Val PROP, g ≤ g' → l ≤ g' → ∀ a, l a ⊢ lwpI s J r g' a) :
    l (i, E, e, Φ) ⊢ lwpI s J r g (i, E, e, Φ) :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_cofix (preI_mono s J) lwp.clo_monotone
    fun g' hg hl => Lattice.pi_le_iff_entails.2 (h g' hg hl)) (i, E, e, Φ)

/-- Coinduction for the configurations `(i x, E x, e x, Φ x)` under `I x`
(`Lattice.gpaco_cofix_indexed`). -/
theorem lwpI_cofix_indexed {A : Type _} {I : A → PROP} {i : A → ThreadId} {E : A → CoPset}
    {e : A → Expr} {Φ : A → Val → PROP}
    (h : ∀ g' : lwp.Hyp_gen Expr Val PROP, g ≤ g' → (∀ x, I x ⊢ g' (i x, E x, e x, Φ x)) →
      ∀ x, I x ⊢ lwpI s J r g' (i x, E x, e x, Φ x))
    (x : A) : I x ⊢ lwpI s J r g (i x, E x, e x, Φ x) :=
  Lattice.gpaco_cofix_indexed (preI_mono s J) lwp.clo_monotone
    (a := fun x => (i x, E x, e x, Φ x)) h x

/-- Coinduction in the proof mode over a family with its threads and masks, with `g ≤ g'` as a
fact (`lwpI_cofix_indexed` at `□ P ∗ I x`). -/
theorem lwpI_coind_gen_le {A : Type _} {I : A → PROP} {i : A → ThreadId} {E : A → CoPset}
    {e : A → Expr} {Φ : A → Val → PROP} :
    □ (∀ g' : lwp.Hyp_gen Expr Val PROP, ⌜g ≤ g'⌝ -∗
        □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lwpI s J r g' (i x, E x, e x, Φ x)) ⊢
      ∀ x, I x -∗ lwpI s J r g (i x, E x, e x, Φ x) := by
  suffices h : ∀ P : PROP, (P ⊢ ∀ g' : lwp.Hyp_gen Expr Val PROP, ⌜g ≤ g'⌝ -∗
      □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lwpI s J r g' (i x, E x, e x, Φ x)) →
      □ P ⊢ ∀ x, I x -∗ lwpI s J r g (i x, E x, e x, Φ x) from h _ .rfl
  intro P hP
  have key := lwpI_cofix_indexed (s := s) (J := J) (r := r) (g := g)
    (I := fun x => iprop(□ P ∗ I x)) (i := i) (E := E) (e := e) (Φ := Φ) fun g' hg hl x => by
      iintro ⟨#HP, HI⟩
      iapply hP $$ HP %g' [] [] %x HI
      · ipureintro
        exact hg
      · iintro !> %z HI
        iapply hl z
        isplitl []
        · iexact HP
        · iexact HI
  iintro #HP %x HI
  iapply key x
  isplitl []
  · iexact HP
  · iexact HI

/-- Coinduction over a family at a fixed thread and mask (`lwp_coind_le`). -/
theorem lwpI_coind_le {A : Type _} {I : A → PROP} {e : A → Expr} {Φ : A → Val → PROP} :
    □ (∀ g' : lwp.Hyp_gen Expr Val PROP, ⌜g ≤ g'⌝ -∗
        □ (∀ x, I x -∗ g' (i, E, e x, Φ x)) -∗
        ∀ x, I x -∗ lwpI s J r g' (i, E, e x, Φ x)) ⊢
      ∀ x, I x -∗ lwpI s J r g (i, E, e x, Φ x) :=
  lwpI_coind_gen_le (i := fun _ => i) (E := fun _ => E)

end Basic

/-! ## Linking -/

section Link

variable {s : Stuckness} {R : PROP}

omit [DecGS PROP K] in
private theorem sep_bigSepL_persistent [Persistent R] {l : List Expr}
    {Ψ : Nat → Expr → PROP} :
    R ∗ ([∗list] j ↦ x ∈ l, Ψ j x) ⊢ [∗list] j ↦ x ∈ l, iprop(R ∗ Ψ j x) := by
  iintro ⟨#HR, H⟩
  iapply BigSepL.bigSepL_impl $$ H
  iintro !> %j %x %_ Hx
  isplitr
  · iexact HR
  · iexact Hx

/-- **The step part of linking.** One step of the program with a persistent `R` framed is a
step whose continuation and forked threads carry `R`; at a value, `R` is dropped. -/
theorem lwp.pre_sep_persistent [Persistent R] {i : ThreadId} {E : CoPset} {e : Expr}
    {Φ : Val → PROP} {X : ThreadId → CoPset → Expr → (Val → PROP) → PROP} :
    R ∗ lwp.pre s X i E e Φ ⊢ lwp.pre s (fun i E e Φ => iprop(R ∗ X i E e Φ)) i E e Φ := by
  iintro ⟨#HR, Hpre⟩
  unfold lwp.pre
  cases toVal e with
  | some v => iexact Hpre
  | none =>
    iapply lwp.step_mono $$ [] Hpre
    iintro %e₂ %len %efs ⟨Hx, Hefs⟩
    isplitl [Hx]
    · isplitr
      · iexact HR
      · iexact Hx
    · iapply sep_bigSepL_persistent
      isplitr
      · iexact HR
      · iexact Hefs

/-- `R ∗ ·` on families. -/
abbrev lwp.sepHyp (R : PROP) (X : lwp.Hyp_gen Expr Val PROP) : lwp.Hyp_gen Expr Val PROP :=
  fun a => iprop(R ∗ X a)

/-- `R -∗ ·` on families, the right adjoint of `lwp.sepHyp R`. -/
private abbrev lwp.wandHyp (R : PROP) (Y : lwp.Hyp_gen Expr Val PROP) : lwp.Hyp_gen Expr Val PROP :=
  fun a => iprop(R -∗ Y a)

omit [DecGS PROP K] in
private theorem lwp.sepHyp_le_iff (X Y : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R X ≤ Y ↔ X ≤ lwp.wandHyp R Y := by
  rw [Lattice.pi_le_iff_entails, Lattice.pi_le_iff_entails]
  exact ⟨fun h a => wand_intro (sep_comm.1.trans (h a)), fun h a => wand_elim_swap (h a)⟩

omit [Fairness.Assumptions Idx Expr State] [DecGS PROP K]
  [Crash Expr State Event Val] L in
/-- `R ∗ ·` commutes with bind (`R` persistent: it goes to the expression and to the
continuation). -/
theorem lwp.bindClo_sepHyp [Persistent R] (W : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R (lwp.bindClo W) ≤ lwp.bindClo (lwp.sepHyp R W) :=
  Lattice.pi_le_iff_entails.2 fun ⟨i, E, e', Φ⟩ => by
  dsimp only [lwp.bindClo, lwp.sepHyp]
  iintro ⟨#HR, %K, %E', %e, %Ψ, %h, H, HK⟩
  iexists K, E', e, Ψ
  isplitr
  · ipureintro
    exact h
  isplitl [H]
  · isplitr
    · iexact HR
    · iexact H
  · iintro %v HΨ
    isplitr
    · iexact HR
    · iapply HK $$ HΨ

omit [Fairness.Assumptions Idx Expr State] in
theorem lwp.weakenClo_sepHyp (W : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R (lwp.weakenClo W) ≤ lwp.weakenClo (lwp.sepHyp R W) :=
  Lattice.pi_le_iff_entails.2 fun ⟨i, E, e, Φ⟩ => by
  dsimp only [lwp.weakenClo, lwp.sepHyp]
  iintro ⟨HR, %E', %Ψ, %h, H, HK⟩
  iexists E', Ψ
  isplitr
  · ipureintro
    exact h
  isplitl [HR H]
  · isplitl [HR]
    · iexact HR
    · iexact H
  · iexact HK

omit [Fairness.Assumptions Idx Expr State] in
theorem lwp.mupdClo_sepHyp (W : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R (lwp.mupdClo W) ≤ lwp.mupdClo (lwp.sepHyp R W) :=
  Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ => mupd_frame_left

omit [Fairness.Assumptions Idx Expr State] in
/-- `R ∗ ·` commutes with the custody of the state interpretation: `R` is carried into the
premise and framed through its updates. -/
theorem lwp.stateInterpClo_sepHyp (W : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R (lwp.stateInterpClo W) ≤ lwp.stateInterpClo (lwp.sepHyp R W) :=
  Lattice.pi_le_iff_entails.2 fun ⟨i, E, e, Φ⟩ => by
  dsimp only [lwp.stateInterpClo, lwp.sepHyp]
  iintro ⟨HR, %he, %E', H⟩
  isplitr
  · ipureintro
    exact he
  iexists E'
  iintro %K %n %σ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ %es %tp %hK %hi Hs with H
  imodintro
  iapply mupdBase_wand $$ [HR] H
  iintro H
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iapply mupd_frame_left
  iframe HR
  iexact H

/-- A left adjoint bounds a binary join by bounding both arguments. -/
private theorem galois_sup_le {L M : Type _} [Lattice.CompleteLattice L]
    [Lattice.CompleteLattice M] {l : L → M} {u : M → L} (h : ∀ x y, l x ≤ y ↔ x ≤ u y)
    {x y : L} {z : M} (hx : l x ≤ z) (hy : l y ≤ z) : l (x ⊔ y) ≤ z :=
  (h _ z).2 (Lattice.sup_le ((h x z).1 hx) ((h y z).1 hy))

omit [Fairness.Assumptions Idx Expr State] in
/-- `R ∗ ·` maps the closure of `lWP` into itself. -/
theorem lwp.clo_sepHyp [Persistent R] (W : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R (lwp.clo W) ≤ lwp.clo (lwp.sepHyp R W) :=
  galois_sup_le (lwp.sepHyp_le_iff (R := R))
    (galois_sup_le (lwp.sepHyp_le_iff (R := R))
      (galois_sup_le (lwp.sepHyp_le_iff (R := R))
        (Lattice.le_trans (lwp.bindClo_sepHyp W) lwp.bindClo_le_clo)
        (Lattice.le_trans (lwp.weakenClo_sepHyp W) lwp.weakenClo_le_clo))
      (Lattice.le_trans (lwp.mupdClo_sepHyp W) lwp.mupdClo_le_clo))
    (Lattice.le_trans (lwp.stateInterpClo_sepHyp W) lwp.stateInterpClo_le_clo)

/-- The step part of linking on families. -/
theorem lwp.Internal.pre'_sepHyp [Persistent R] (X : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R (pre' s X) ≤ pre' s (lwp.sepHyp R X) := fun ⟨_, _, _, _⟩ =>
  lwp.pre_sep_persistent

/-- **Linking.** For a persistent `R`, client code against `J` with `R` is client code against
`J'`, provided every operation of `J` with `R` is implemented against `J'` by a judgment whose
guarded hypothesis is client code with `R` (after at least one step, the implementation may
continue as client code, in tail position or under its own evaluation context). -/
theorem lwpI_link {J J' : lwp.Iface_gen Expr Val PROP} [Persistent R]
    (hlink : ∀ a, R ∗ J.op (lwp.client s J) a ⊢
      lwpI s J' ⊥ (lwp.sepHyp R (lwp.client s J)) a) :
    ∀ a, R ∗ lwp.client s J a ⊢ lwp.client s J' a := by
  have key := Lattice.gpaco_bot_sim (F₁ := preI s J) (clo₁ := lwp.clo) (F₂ := preI s J')
    (clo₂ := lwp.clo) (r₂ := ⊥) (g₂ := ⊥) (ρ := lwp.sepHyp R) (ρ' := lwp.wandHyp R)
    (preI_mono s J) (preI_mono s J') lwp.clo_monotone lwp.sepHyp_le_iff lwp.clo_sepHyp
    fun g' _ hl => galois_sup_le lwp.sepHyp_le_iff
      (Lattice.le_trans (lwp.Internal.pre'_sepHyp _)
        (Lattice.le_trans (pre'_mono s (Lattice.le_trans hl lwpI_base)) lwpI_step))
      (Lattice.le_trans (Lattice.pi_le_iff_entails.2 hlink)
        (lwpI_hyp_mono (Lattice.le_refl _) hl))
  exact Lattice.pi_le_iff_entails.1 key

/-- The linking obligation of a union of interfaces, from those of its two parts. -/
theorem lwpI_link_union {J J₁ J₂ J' : lwp.Iface_gen Expr Val PROP}
    (h₁ : ∀ a, R ∗ J₁.op (lwp.client s J) a ⊢ lwpI s J' ⊥ (lwp.sepHyp R (lwp.client s J)) a)
    (h₂ : ∀ a, R ∗ J₂.op (lwp.client s J) a ⊢ lwpI s J' ⊥ (lwp.sepHyp R (lwp.client s J)) a) :
    ∀ a, R ∗ (J₁ ∪ J₂).op (lwp.client s J) a ⊢
      lwpI s J' ⊥ (lwp.sepHyp R (lwp.client s J)) a := fun a =>
  (sep_mono_right (BIBase.Entails.of_eq (congrFun (Lattice.pi_sup_eq _ _) a))).trans <|
    sep_or_left.1.trans <| or_elim (h₁ a) (h₂ a)

/-- Linking against the empty residual interface: a plain `lWP`. -/
theorem lwpI_link_closed {J : lwp.Iface_gen Expr Val PROP} [Persistent R]
    (hlink : ∀ a, R ∗ J.op (lwp.client s J) a ⊢
      lwpI s ∅ ⊥ (lwp.sepHyp R (lwp.client s J)) a)
    {i : ThreadId} {E : CoPset} {e : Expr} {Φ : Val → PROP} :
    R ∗ lwp.client s J (i, E, e, Φ) ⊢ lWP e @ s; i; E {{ Φ }} :=
  (lwpI_link hlink (i, E, e, Φ)).trans (BIBase.Entails.of_eq lwpI_empty)

/-- **An implementation by a plain specification, for a first-order operation.** A plain `lWP`
of a non-value `e` and a continuation from its postcondition into the guarded hypothesis give
`lwpI` at any hypotheses: one step of the plain judgment (`lwp_unfold`), then bind in the empty
context, the continuation being usable after the step. -/
theorem lwpI_of_lwp_guarded {J : lwp.Iface_gen Expr Val PROP} {r g : lwp.Hyp_gen Expr Val PROP}
    {i : ThreadId} {E : CoPset} {e : Expr} {Φ Q : Val → PROP} (he : toVal e = none) :
    lWP e @ s; i; E {{ Q }} ∗ (∀ w, Q w -∗ g (i, E, (w : Expr), Φ)) ⊢
      lwpI s J r g (i, E, e, Φ) := by
  iintro ⟨H, HK⟩
  iapply lwpI_step_apply
  icases lwp_unfold.1 $$ H with H
  rw [lwp.pre_of_toVal_none he, lwp.pre_of_toVal_none he]
  iapply lwp.step_mono $$ [HK] H
  iintro %e₂ %len %efs ⟨H, Hefs⟩
  isplitl [H HK]
  · rw [← EvContext.fill_empty (Ectx := Ectx) e₂]
    iapply lwpI_bind_wand (EvContextOps.empty : Ectx) (Ψ := Q) Std.LawfulSet.subset_refl
    isplitl [H]
    · rw [EvContext.fill_empty]
      iapply lwp_lwpI
      iapply lwp_plain $$ H
    · iintro %w Hw
      rw [EvContext.fill_empty]
      iapply lwpI_base_apply
      iapply HK $$ Hw
  · iapply BigSepL.bigSepL_impl $$ Hefs
    iintro !> %j %ef %_ Hef
    iapply lwp_lwpI
    iapply lwp_plain $$ Hef

/-- **Running client code from the guarded hypothesis, under bind.** In an implementation proved
at `lWP⟨G, G⟩` where `G` contains client code with `R` (after a step of `lwp_lwpI_gen_apply`, or
any `G` above it after `lwp_coind`), client code `e` against `J`, at any postcondition `Ψ`, runs
under an evaluation context `K` of the implementation, which continues afterwards. -/
theorem lwp_run_client {J : lwp.Iface_gen Expr Val PROP} {G : lwp.Hyp_gen Expr Val PROP}
    [Persistent R]
    (hG : lwp.sepHyp R (lwp.client s J) ≤ G) (K : Ectx) [Language.Context (fill (Expr := Expr) K)]
    {i : ThreadId} {E : CoPset} {e : Expr} {Ψ Φ : Val → PROP} :
    R ∗ lwp.client s J (i, E, e, Ψ) ∗
        (∀ v, Ψ v -∗ lWP⟨G, G⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }}) ⊢
      lWP⟨G, G⟩ (fill K e) @ s; i; E {{ Φ }} := by
  iintro ⟨#HR, H, HK⟩
  iapply lwp_bind K
  iapply lwp_base
  iapply (Lattice.pi_le_iff_entails.1 hG)
  isplitr
  · iexact HR
  · iapply lwpI_wand $$ H HK

/-- `lwp_run_client` in the empty context: the implementation continues after the client code
returns. -/
theorem lwp_run_client_tail {J : lwp.Iface_gen Expr Val PROP} {G : lwp.Hyp_gen Expr Val PROP}
    [Persistent R]
    (hG : lwp.sepHyp R (lwp.client s J) ≤ G)
    {i : ThreadId} {E : CoPset} {e : Expr} {Ψ Φ : Val → PROP} :
    R ∗ lwp.client s J (i, E, e, Ψ) ∗
        (∀ v, Ψ v -∗ lWP⟨G, G⟩ ((v : Val) : Expr) @ s; i; E {{ Φ }}) ⊢
      lWP⟨G, G⟩ e @ s; i; E {{ Φ }} := by
  have h := lwp_run_client (s := s) (R := R) (i := i) (E := E) (e := e) (Ψ := Ψ) (Φ := Φ) hG
    (EvContextOps.empty : Ectx)
  simp only [EvContext.fill_empty] at h
  exact h

end Link

end Lwp

end Lantana
