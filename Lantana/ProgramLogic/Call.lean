/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Interface

/-! # Specifications of operations

`lwp.CallSpec_gen Expr Val PROP` is the specification of one operation as data: the type `Arg`
of the arguments a caller chooses, the call `call a` (not a value), the masks at which it is
called, a precondition `pre X a i` in which the family `X` stands for client code (callbacks;
monotone in `X`, for free when `X` does not occur), and a postcondition `post a i v`. `C.iface` is the
interface with this one operation. `lwp_call` is the rule of a call at any interface that
contains `C.iface` (`lwp.Iface_gen.Sub`), at the judgment where clients are proved.
`C.Implements s R X` says that under `R` the plain judgment proves the triple of `C` at the
family `X`; `lwp.CallSpec_gen.Implements.link` turns it into the obligation of `lwpI_link` for
`C.iface` (unions by `lwpI_link_union`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (ToVal toVal Language EvContext)
open scoped NoStepIndex.Lattice

universe v

/-- The specification of an operation: thread `i` calls `call a` at a mask `E` with `mask a E`,
from the precondition `pre X a i`, and continues at the returned value `v` with `post a i v`. -/
structure lwp.CallSpec_gen (Expr Val : Type) (PROP : Type _) [BI PROP] [ToVal Expr Val] where
  /-- The arguments of a call, chosen by the caller. -/
  Arg : Type v
  /-- The call. -/
  call : Arg → Expr
  /-- A call is not a value. -/
  call_not_value : ∀ a, toVal (call a) = none := by intro _; rfl
  /-- The masks at which the operation is called. -/
  mask : Arg → CoPset → Prop
  /-- The precondition of thread `i`, where the family `X` stands for client code. -/
  pre : lwp.Hyp_gen Expr Val PROP → Arg → ThreadId → PROP
  /-- The postcondition at the returned value. -/
  post : Arg → ThreadId → Val → PROP
  /-- The precondition is monotone in the family (by reflexivity when it does not occur). -/
  pre_mono : ∀ ⦃X Y : lwp.Hyp_gen Expr Val PROP⦄, X ≤ Y → ∀ a i, pre X a i ⊢ pre Y a i := by
    intros; exact .rfl

namespace lwp.CallSpec_gen

variable {Expr Val : Type} {PROP : Type _} [BI PROP] [ToVal Expr Val]

/-- The interface with the one operation `C`: on the family `X` of continuations, the call at a
mask of `C`, its precondition, and the caller's configuration at the returned value in `X`. -/
def iface (C : lwp.CallSpec_gen Expr Val PROP) : lwp.Iface_gen Expr Val PROP where
  op X := fun (i, E, e, Φ) => iprop(∃ a : C.Arg, ⌜e = C.call a ∧ C.mask a E⌝ ∗ C.pre X a i ∗
    ∀ v, C.post a i v -∗ X (i, E, ((v : Val) : Expr), Φ))
  mono _ _ h := Lattice.pi_le_iff_entails.2 fun (i, _, _, _) =>
    exists_mono fun a => sep_mono_right <| sep_mono (C.pre_mono h a i) <|
      forall_mono fun _ => wand_mono_right (Lattice.pi_le_iff_entails.1 h _)

theorem iface_op (C : lwp.CallSpec_gen Expr Val PROP) (X : lwp.Hyp_gen Expr Val PROP) (i : ThreadId)
    (E : CoPset) (e : Expr) (Φ : Val → PROP) :
    C.iface.op X (i, E, e, Φ) = iprop(∃ a : C.Arg, ⌜e = C.call a ∧ C.mask a E⌝ ∗ C.pre X a i ∗
      ∀ v, C.post a i v -∗ X (i, E, ((v : Val) : Expr), Φ)) := rfl

end lwp.CallSpec_gen

section Lwp

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]
variable {s : Stuckness} {J J' : lwp.Iface_gen Expr Val PROP} {r g : lwp.Hyp_gen Expr Val PROP}
  {R : PROP} {i : ThreadId} {E : CoPset} {Φ : Val → PROP}

/-- **The call of an operation** `C` at an interface `J` that contains it (by instance search),
at the judgment `lWP⟨X, X⟩` where clients are proved, `X = lwpI s J r g` (client code:
`r = g = ⊥`): the caller gives the arguments `a`, a mask of `C`, and the precondition with its
callbacks at `lwpI s J g g`. -/
theorem lwp_call (C : lwp.CallSpec_gen Expr Val PROP) [C.iface.Sub J] (a : C.Arg)
    (hE : C.mask a E) :
    C.pre (lwpI s J g g) a i ⊢ (∀ v, C.post a i v -∗ Φ v) -∗
      lWP⟨lwpI s J r g, lwpI s J r g⟩ (C.call a) @ s; i; E {{ Φ }} := by
  iintro Hpre HΦ
  iapply lwp_base
  iapply lwpI_op_of_sub C.iface
  rw [lwp.CallSpec_gen.iface_op]
  iexists a
  isplitr
  · ipureintro
    exact ⟨rfl, hE⟩
  isplitl [Hpre]
  · iexact Hpre
  iintro %v Hv
  iapply lwpI_value'
  iapply HΦ $$ Hv

namespace lwp.CallSpec_gen

/-- Under `R`, the plain judgment proves the triple of `C` with its precondition at the family
`X` (for a first-order operation at every `X`; linking takes `X` to be client code). -/
def Implements (C : lwp.CallSpec_gen Expr Val PROP) (s : Stuckness) (R : PROP)
    (X : lwp.Hyp_gen Expr Val PROP) : Prop :=
  ∀ a i E, C.mask a E → R ∗ C.pre X a i ⊢ lWP (C.call a) @ s; i; E {{ v, C.post a i v }}

/-- **An implementation discharges the obligation of `lwpI_link` for `C.iface`**: a call by
client code against `J`, with the persistent `R`, runs against any `J'` by the implementation
(`lwpI_of_lwp_guarded`), and the caller continues as client code with `R`. -/
theorem Implements.link {C : lwp.CallSpec_gen Expr Val PROP} [Persistent R]
    (h : C.Implements s R (lwp.client s J)) :
    ∀ a, R ∗ C.iface.op (lwp.client s J) a ⊢ lwpI s J' ⊥ (lwp.sepHyp R (lwp.client s J)) a := by
  rintro ⟨i, E, e, Φ⟩
  rw [iface_op]
  iintro ⟨#HR, %a, %⟨he, hE⟩, Hpre, HK⟩
  subst he
  iapply lwpI_of_lwp_guarded (C.call_not_value a)
  isplitl [Hpre]
  · iapply h a i E hE
    isplitr
    · iexact HR
    · iexact Hpre
  · iintro %w Hw
    isplitr
    · iexact HR
    · iapply HK $$ Hw

end lwp.CallSpec_gen

end Lwp

end Lantana
