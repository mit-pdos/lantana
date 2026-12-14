import NoStepIndex.ProgramLogic.Judgment.Core

/-! # Interfaces

An *interface* (`Iface`) is the specification of the operations that a program uses without
implementing them: `J W a` says that the configuration `a` (a mask, an expression and a
postcondition) is at an operation, that its precondition holds, and that the program continues
at the configurations of the family `W`. This file gives:

* the empty interface `∅` and unions `∪`;
* the lattice of interfaces (`J ≤ J'`, `Iface.le_refl`, `Iface.le_trans`, `Iface.empty_le`,
  `Iface.le_union_left`, `Iface.le_union_right`, `Iface.union_le`);
* the classes of interfaces that the rules ask for, each closed under `∅` and `∪`: monotonicity
  in the mask (`Iface.MaskMono`), no operation at a value (`Iface.NotValue`, for the inversion at
  a value only), and composability (`Iface.Composable`: an operation under any evaluation context
  and with any frame, and monotonicity in the mask), with the composition of evaluation contexts
  (`context_comp`).

The interface of a call specification is in `ProgramLogic/Judgment/CallSpec.lean`; the weakest
precondition against an interface in `ProgramLogic/Judgment/Judgment.lean`. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

/-! ## Interfaces -/

/-- An interface: the specification of the operations that a program uses without implementing
them. `J W a` says that the configuration `a` (a mask, an expression and a postcondition) is at
an operation of the interface, that the precondition of the operation holds, and that the
configurations at which the program continues after the operation are in the family `W`. -/
structure Iface (PROP : Type _) [BI PROP] (Nm Expr Val : Type _) where
  /-- The specification of the operations, as a predicate transformer on families of
  configurations. -/
  op : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP
  /-- An interface is monotone in the family of the continuations. -/
  mono : Mono op

namespace Iface

variable {PROP : Type _} [BI PROP] {Nm Expr Val : Type _}

/-- An interface applies as its predicate transformer. -/
instance : CoeFun (Iface PROP Nm Expr Val)
    (fun _ => (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP) :=
  ⟨Iface.op⟩

/-- The empty interface: no operation. A program verified against it is closed. -/
instance : EmptyCollection (Iface PROP Nm Expr Val) :=
  ⟨⟨fun _ _ => iprop(False), fun _ _ _ _ => .rfl⟩⟩

/-- The union of two interfaces: the operations of both. -/
instance : Union (Iface PROP Nm Expr Val) :=
  ⟨fun J₁ J₂ => ⟨fun W a => iprop(J₁ W a ∨ J₂ W a),
    fun _ _ h a => or_mono (J₁.mono h a) (J₂.mono h a)⟩⟩

/-- The order on interfaces: `J ≤ J'` when every operation of `J` is one of `J'`, for every
family of continuations. -/
instance : LE (Iface PROP Nm Expr Val) := ⟨fun J J' => ∀ W a, J W a ⊢ J' W a⟩

/-- An interface is *monotone in the mask* when an operation at a mask is one at every larger
mask, for a family of continuations that is monotone in the mask. The empty interface and unions
are monotone in the mask, and so is every composable interface (`Iface.Composable` extends this
class). -/
class MaskMono (J : Iface PROP Nm Expr Val) : Prop where
  /-- An operation at a mask is one at every larger mask, for a family of continuations that is
  monotone in the mask. -/
  mask_mono : ∀ (W : NSet Nm × Expr × (Val → PROP) → PROP),
    (∀ E E' e Φ, NSet.Subset E E' → W (E, e, Φ) ⊢ W (E', e, Φ)) →
    ∀ E E' e Φ, NSet.Subset E E' → J W (E, e, Φ) ⊢ J W (E', e, Φ)

/-- The empty interface is monotone in the mask: it has no operation. -/
instance maskMono_empty : (∅ : Iface PROP Nm Expr Val).MaskMono :=
  ⟨fun _ _ _ _ _ _ _ => .rfl⟩

/-- The union of two interfaces that are monotone in the mask is monotone in the mask. -/
instance maskMono_union {J₁ J₂ : Iface PROP Nm Expr Val} [h₁ : J₁.MaskMono] [h₂ : J₂.MaskMono] :
    (J₁ ∪ J₂).MaskMono :=
  ⟨fun W hW E E' e Φ hE =>
    or_mono (h₁.mask_mono W hW E E' e Φ hE) (h₂.mask_mono W hW E E' e Φ hE)⟩

end Iface

/-! ## The lattice of interfaces -/

namespace Iface

variable {PROP : Type _} [BI PROP] {Nm Expr Val : Type _}
  {J J₁ J₂ J₃ : Iface PROP Nm Expr Val}

/-- The order on interfaces is reflexive. -/
theorem le_refl (J : Iface PROP Nm Expr Val) : J ≤ J :=
  fun _ _ => .rfl

/-- The order on interfaces is transitive. -/
theorem le_trans (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ J₃) : J₁ ≤ J₃ :=
  fun W a => (h₁ W a).trans (h₂ W a)

/-- Transitivity of the order on interfaces, for `calc`. -/
instance : Trans (α := Iface PROP Nm Expr Val) (· ≤ ·) (· ≤ ·) (· ≤ ·) :=
  ⟨le_trans⟩

/-- The empty interface is the least interface. -/
theorem empty_le (J : Iface PROP Nm Expr Val) : ∅ ≤ J :=
  fun _ _ => false_elim

/-- An interface is contained in its union with another, on the left. -/
theorem le_union_left : J₁ ≤ J₁ ∪ J₂ :=
  fun _ _ => or_intro_l

/-- An interface is contained in its union with another, on the right. -/
theorem le_union_right : J₂ ≤ J₁ ∪ J₂ :=
  fun _ _ => or_intro_r

/-- The union of two interfaces is their least upper bound. -/
theorem union_le (h₁ : J₁ ≤ J) (h₂ : J₂ ≤ J) : J₁ ∪ J₂ ≤ J :=
  fun W a => or_elim (h₁ W a) (h₂ W a)

end Iface

section

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

variable {J : Iface PROP Nm Expr Val}

/-! ## Evaluation contexts and composable interfaces -/

/-- Evaluation contexts compose. -/
theorem context_comp {K₁ K₂ : Expr → Expr} (h₁ : Context K₁) (h₂ : Context K₂) :
    Context (fun e => K₁ (K₂ e)) where
  toVal_eq_none_fill h := h₁.toVal_eq_none_fill (h₂.toVal_eq_none_fill h)
  primStep_fill h := h₁.primStep_fill (h₂.primStep_fill h)
  primStep_fill_inv h hstep := by
    obtain ⟨e₂, rfl, hstep₂⟩ := h₁.primStep_fill_inv (h₂.toVal_eq_none_fill h) hstep
    obtain ⟨e₃, rfl, hstep₃⟩ := h₂.primStep_fill_inv h hstep₂
    exact ⟨e₃, rfl, hstep₃⟩

/-- An interface with *no operation at a value*. It gives the inversion of the weakest
precondition at a value (`pwp_value_inv`), and nothing else asks for it. The empty interface has
none, nor has the union of two such interfaces (`Iface.notValue_empty`, `Iface.notValue_union`)
or the interface of a call specification (`CallSpec.notValue_iface`). -/
class Iface.NotValue (J : Iface PROP Nm Expr Val) : Prop where
  /-- No operation at a value. -/
  not_value : ∀ (W : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (v : Val)
    (Φ : Val → PROP), J W (E, ofVal v, Φ) ⊢ False

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The empty interface has no operation at a value. -/
instance Iface.notValue_empty : (∅ : Iface PROP Nm Expr Val).NotValue where
  not_value _ _ _ _ := .rfl

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The union of two interfaces with no operation at a value has none. -/
instance Iface.notValue_union {J₁ J₂ : Iface PROP Nm Expr Val} [h₁ : J₁.NotValue]
    [h₂ : J₂.NotValue] : (J₁ ∪ J₂).NotValue where
  not_value W E v Φ := or_elim (h₁.not_value W E v Φ) (h₂.not_value W E v Φ)

/-- A *composable* interface: an operation may be used under any evaluation context `ctx` and
with any frame `F` (the continuations of the operation that are continuations of the calling
thread, at the mask and with the postcondition of the caller, may instead run under `ctx`, with
another postcondition, and carry `F`); and it is monotone in the mask (`Iface.MaskMono`). These
two make the closure of the weakest precondition weakly compatible with its step
(`wpClo_wcompatible`), and they are all it asks; the inversion at a value asks in addition for no
operation at a value (`Iface.NotValue`, `pwp_value_inv`). The empty interface is composable, so
is the union of two composable interfaces, and so is the interface of a call specification
(`CallSpec.iface`). -/
class Iface.Composable (J : Iface PROP Nm Expr Val) : Prop extends J.MaskMono where
  /-- An operation under an evaluation context, with a frame. -/
  ctx_frame : ∀ (ctx : Expr → Expr) [Context ctx] (F : PROP)
    (W : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Ψ Φ : Val → PROP),
    J W (E, e, Ψ) ∗ F ⊢
      J (fun a => iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗ W (E, e', Ψ) ∗ F) ∨ W a)) (E, ctx e, Φ)

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The empty interface is composable. -/
instance Iface.composable_empty : (∅ : Iface PROP Nm Expr Val).Composable where
  toMaskMono := Iface.maskMono_empty
  ctx_frame _ _ _ _ _ _ _ _ := wand_elim false_elim

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The union of two composable interfaces is composable. -/
instance Iface.composable_union {J₁ J₂ : Iface PROP Nm Expr Val} [h₁ : J₁.Composable]
    [h₂ : J₂.Composable] : (J₁ ∪ J₂).Composable where
  toMaskMono := Iface.maskMono_union
  ctx_frame ctx _ F W E e Ψ Φ := sep_or_right.1.trans
    (or_mono (h₁.ctx_frame ctx F W E e Ψ Φ) (h₂.ctx_frame ctx F W E e Ψ Φ))

section maskMono

variable [J.MaskMono] {E E' : NSet Nm} {e : Expr} {Φ : Val → PROP}

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- An operation of an interface that is monotone in the mask, at a mask, is one at any larger
mask, for a family of continuations that is monotone in the mask. -/
theorem iface_mask_mono {W : NSet Nm × Expr × (Val → PROP) → PROP}
    (hW : ∀ E E' e Φ, NSet.Subset E E' → W (E, e, Φ) ⊢ W (E', e, Φ))
    (hE : NSet.Subset E E') : J W (E, e, Φ) ⊢ J W (E', e, Φ) :=
  Iface.MaskMono.mask_mono W hW E E' e Φ hE

end maskMono

section composable

variable [J.Composable] {E : NSet Nm} {e : Expr} {v : Val} {Φ Ψ : Val → PROP}

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- An operation of a composable interface under an evaluation context, with a frame. -/
theorem iface_ctx_frame (ctx : Expr → Expr) [Context ctx] {F : PROP}
    {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    J W (E, e, Ψ) ∗ F ⊢
      J (fun a => iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗ W (E, e', Ψ) ∗ F) ∨ W a)) (E, ctx e, Φ) :=
  Iface.Composable.ctx_frame State Obs ctx F W E e Ψ Φ

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
include State Obs in
/-- An operation of a composable interface with a frame on its postcondition (`iface_ctx_frame`
with the empty context). -/
theorem iface_post_frame {F : PROP} {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    J W (E, e, Ψ) ∗ F ⊢
      J (fun a => iprop((∃ e', ⌜a = (E, e', Φ)⌝ ∗ W (E, e', Ψ) ∗ F) ∨ W a)) (E, e, Φ) :=
  iface_ctx_frame (State := State) (Obs := Obs) (ctx := id)

end composable

end

end NoStepIndex
