/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Knowledge.Claims

/-! # A family of claims read along a key

A family `A'` over `C'` is the family `A` over `C` read along `key : C' → C` at a knowledge `G`
(`lwp.Claims.Along`) when, at the knowledge `G ∘ key`, the decoder, the mask, the expression and
the pre- and postconditions of each `c` are those of `key c` at `G`. Then the licence of `A'` is
part of that of `A` (`lwp.Claims.Along.runSpec_le`), a valid claim of `A'` is a valid claim of
`A` (`lwp.Claims.Along.valid`), and a knowledge consistent for `A` is consistent for `A'` along
the key (`lwp.Claims.Along.consistent`): a proof about a family keyed by its own type runs in a
family with more claims. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (ToVal Language EvContext)
open lwp.Internal

namespace lwp.Claims

variable {Expr Val : Type} {PROP : Type _} [BI PROP] [ToVal Expr Val] {K C C' : Type _}

/-- The family `A'` is the family `A` read along `key` at the knowledge `G`: at `G ∘ key`, the
decoder, the mask, the expression, the precondition and the postcondition of `c` are those of
`key c` at `G`. -/
structure Along (A' : lwp.Claims Expr Val PROP K C') (A : lwp.Claims Expr Val PROP K C)
    (key : C' → C) (G : C → PROP) : Prop where
  dec_eq : A'.dec (fun c => G (key c)) = A.dec G
  mask_eq : ∀ c, A'.mask c = A.mask (key c)
  expr_eq : ∀ c, A'.expr c = A.expr (key c)
  pre_eq : ∀ c i, A'.pre (fun c => G (key c)) c i = A.pre G (key c) i
  post_eq : ∀ c i v, A'.post (fun c => G (key c)) c i v = A.post G (key c) i v

variable {A' : lwp.Claims Expr Val PROP K C'} {A : lwp.Claims Expr Val PROP K C} {key : C' → C}
  {G : C → PROP}

/-- Along a key, the licence of `A'` at `G ∘ key` is part of the licence of `A` at `G`. -/
theorem Along.runSpec_le (h : A'.Along A key G) :
    (A'.runSpec fun c => G (key c)).iface ≤ (A.runSpec G).iface := by
  intro X
  refine Lattice.pi_le_iff_entails.2 fun ⟨i, E, e, Φ⟩ => runSpec_op.1.trans ?_
  refine BIBase.Entails.trans ?_ runSpec_op.2
  simp only [h.mask_eq, h.expr_eq, h.pre_eq, h.post_eq]
  iintro ⟨%c, Hp, HG, Hpre, HK⟩
  iexists key c
  iframe

end lwp.Claims

section Lwp

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {GS : GSig} {Nm K : Type _}
  [LogicG PROP GS Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [ModelGS_gen Idx GS] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterpDec Expr State Event PROP K]
variable {C C' : Type _} {A' : lwp.Claims Expr Val PROP K C'} {A : lwp.Claims Expr Val PROP K C}
  {key : C' → C} {G : C → PROP} {s : Stuckness} {J : lwp.Iface_gen Expr Val PROP}

namespace lwp.Claims

/-- **Along a key, a valid claim of `A'` is a valid claim of `A`**: the licence of `A'` is part of
that of `A`. -/
theorem Along.valid (h : A'.Along A key G) (c : C') :
    A'.valid s J (fun c => G (key c)) c ⊢ A.valid s J G (key c) := by
  have hle : A'.iface J (fun c => G (key c)) ≤ A.iface J G :=
    lwp.Iface_gen.union_mono h.runSpec_le (lwp.Iface_gen.le_refl J)
  have hpost : ∀ i, A'.post (fun c => G (key c)) c i = A.post G (key c) i :=
    fun i => funext (h.post_eq c i)
  unfold lwp.Claims.valid
  rw [h.dec_eq]
  simp only [h.pre_eq, h.expr_eq, h.mask_eq, hpost]
  letI := A.dec G
  exact forall_mono fun i => wand_mono_right (lwp_hyp_mono (fun _ => .rfl)
    fun a => Lattice.pi_le_iff_entails.1 (lwpI_mono_iface hle) a)

/-- **Along a key, a consistent knowledge stays consistent**: from `G (key c)`, the claim `key c`
is valid, and its client code against the licence of `A` is client code against `J`
(`lwp.Claims.Consistent.lwp_close`), so against the licence of `A'`. -/
theorem Along.consistent (h : A'.Along A key G) (hG : A.Consistent s J G) :
    A'.Consistent s J fun c => G (key c) := by
  intro c
  have hpost : ∀ i, A'.post (fun c => G (key c)) c i = A.post G (key c) i :=
    fun i => funext (h.post_eq c i)
  have hclose := hG.lwp_close
  refine (hG (key c)).trans ?_
  unfold lwp.Claims.valid
  rw [h.dec_eq]
  simp only [h.pre_eq, h.expr_eq, h.mask_eq, hpost]
  letI := A.dec G
  exact forall_mono fun i => wand_mono_right (lwp_hyp_mono (fun _ => .rfl)
    fun a => Lattice.pi_le_iff_entails.1 (Lattice.le_trans hclose
      (lwpI_mono_iface (lwp.Iface_gen.le_union_right _ _))) a)

end lwp.Claims

end Lwp

end Lantana
