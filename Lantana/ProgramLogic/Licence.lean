/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Call

/-! # Licences: families of operations gated by tokens

For first-order instances `h : H` with tokens `tok h`, the family of interfaces
(`lwp.Iface_gen.family`) and the family of call specifications (`lwp.CallSpec_gen.family`)
license the operations of the instance `h` to the holder of `tok h`; the interface of the family
of call specifications is the family of their interfaces (`lwp.CallSpec_gen.iface_family`). A
call of an instance with its token is a call of the family (`lwp_call_family`), and
implementations of the instances with a lookup of their handles from the token implement the
family (`lwp.CallSpec_gen.Implements.family`). Running a licensed operation after a step uses that
`lWP⟨⊥, g⟩` is one step into `lWP⟨g, g⟩` (`lwp_bot_unfold`) and that a step may be taken at a
smaller mask (`lwp.step_mask_mono`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (ToVal toVal Language EvContext)
open Iris.ProgramLogic.EvContext (fill)
open scoped NoStepIndex.Lattice

universe v w

/-! ## Families of interfaces -/

namespace lwp.Iface_gen

variable {Expr Val : Type} {PROP : Type _} [BI PROP] {H : Type _} {tok : H → PROP}
  {J : H → lwp.Iface_gen Expr Val PROP} {J' : lwp.Iface_gen Expr Val PROP}
  {X : lwp.Hyp_gen Expr Val PROP} {a : lwp.Internal.Args (Expr := Expr) (Val := Val) (PROP := PROP)}

/-- The family of the interfaces `J h` over the tokens `tok`: an operation of `J h` for an
instance `h` whose token is given. -/
def family (tok : H → PROP) (J : H → lwp.Iface_gen Expr Val PROP) :
    lwp.Iface_gen Expr Val PROP where
  op X a := iprop(∃ h, tok h ∗ (J h).op X a)
  mono _ _ hX := Lattice.pi_le_iff_entails.2 fun a =>
    exists_mono fun h => sep_mono_right (Lattice.pi_le_iff_entails.1 ((J h).mono hX) a)

/-- An operation of the family is an operation of an instance whose token is given. -/
theorem family_op : (family tok J).op X a = iprop(∃ h, tok h ∗ (J h).op X a) := rfl

/-- An operation of the instance `h`, with its token, is an operation of the family. -/
theorem family_intro {h : H} : tok h ∗ (J h).op X a ⊢ (family tok J).op X a :=
  exists_intro (Ψ := fun h => iprop(tok h ∗ (J h).op X a)) h

/-- The family is contained in an interface that contains every instance under its token. -/
theorem family_le (hle : ∀ h X a, tok h ∗ (J h).op X a ⊢ J'.op X a) : family tok J ≤ J' :=
  fun X => Lattice.pi_le_iff_entails.2 fun a => exists_elim fun h => hle h X a

end lwp.Iface_gen

/-! ## Families of call specifications -/

namespace lwp.CallSpec_gen

variable {Expr Val : Type} {PROP : Type _} [BI PROP] [ToVal Expr Val] {H : Type w}
  {tok : H → PROP}

/-- The family of the call specifications `C h` over the tokens `tok`: a call of the instance
`h`, with the arguments of `C h`, from the token of `h` and the precondition of `C h`. -/
def family (tok : H → PROP) (C : H → lwp.CallSpec_gen.{v} Expr Val PROP) :
    lwp.CallSpec_gen.{max w v} Expr Val PROP where
  Arg := (h : H) × (C h).Arg
  call a := (C a.1).call a.2
  call_not_value a := (C a.1).call_not_value a.2
  mask a := (C a.1).mask a.2
  pre X a i := iprop(tok a.1 ∗ (C a.1).pre X a.2 i)
  post a := (C a.1).post a.2
  pre_mono _ _ hX a i := sep_mono_right ((C a.1).pre_mono hX a.2 i)

variable {C : H → lwp.CallSpec_gen.{v} Expr Val PROP} {X : lwp.Hyp_gen Expr Val PROP}

/-- A call of the family is a call of its instance. -/
@[simp] theorem family_call (a : (family tok C).Arg) : (family tok C).call a = (C a.1).call a.2 :=
  rfl

/-- The masks of a call of the family are those of its instance. -/
@[simp] theorem family_mask (a : (family tok C).Arg) (E : CoPset) :
    (family tok C).mask a E = (C a.1).mask a.2 E := rfl

/-- The precondition of a call of the family is the token and the precondition of its
instance. -/
@[simp] theorem family_pre (a : (family tok C).Arg) (i : ThreadId) :
    (family tok C).pre X a i = iprop(tok a.1 ∗ (C a.1).pre X a.2 i) := rfl

/-- The postcondition of a call of the family is that of its instance. -/
@[simp] theorem family_post (a : (family tok C).Arg) (i : ThreadId) (v : Val) :
    (family tok C).post a i v = (C a.1).post a.2 i v := rfl

/-- The interface of the family of call specifications is the family of their interfaces. -/
theorem iface_family {a : lwp.Internal.Args (Expr := Expr) (Val := Val) (PROP := PROP)} :
    (family tok C).iface.op X a ⊣⊢ (lwp.Iface_gen.family tok fun h => (C h).iface).op X a := by
  obtain ⟨i, E, e, Φ⟩ := a
  rw [iface_op, lwp.Iface_gen.family_op]
  simp only [family_call, family_mask, family_pre, family_post]
  constructor
  · iintro ⟨%a, Hp, ⟨Htok, Hpre⟩, HK⟩
    iexists a.1
    isplitl [Htok]
    · iexact Htok
    rw [iface_op]
    iexists a.2
    isplitl [Hp]
    · iexact Hp
    isplitl [Hpre]
    · iexact Hpre
    · iexact HK
  · iintro ⟨%h, Htok, H⟩
    rw [iface_op]
    icases H with ⟨%a, Hp, Hpre, HK⟩
    iexists ⟨h, a⟩
    isplitl [Hp]
    · iexact Hp
    isplitl [Htok Hpre]
    · isplitl [Htok]
      · iexact Htok
      · iexact Hpre
    · iexact HK

/-- The interface of the family is contained in the family of the interfaces. -/
theorem iface_family_le : (family tok C).iface ≤ lwp.Iface_gen.family tok fun h => (C h).iface :=
  fun _ => Lattice.pi_le_iff_entails.2 fun _ => iface_family.1

/-- The family of the interfaces is contained in the interface of the family. -/
theorem family_iface_le : lwp.Iface_gen.family tok (fun h => (C h).iface) ≤ (family tok C).iface :=
  fun _ => Lattice.pi_le_iff_entails.2 fun _ => iface_family.2

end lwp.CallSpec_gen

section Lwp

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]
variable {s : Stuckness} {J : lwp.Iface_gen Expr Val PROP} {r g : lwp.Hyp_gen Expr Val PROP}
  {R : PROP} {i : ThreadId} {E E' : CoPset} {e : Expr} {Φ : Val → PROP}
  {H : Type w} {tok : H → PROP} {C : H → lwp.CallSpec_gen.{v} Expr Val PROP}

/-- **The call of an instance of a family**, with its token, at an interface that contains the
family (`lwp_call` at the family). -/
theorem lwp_call_family [(lwp.CallSpec_gen.family tok C).iface.Sub J] (h : H) (a : (C h).Arg)
    (hE : (C h).mask a E) :
    tok h ∗ (C h).pre (lwpI s J g g) a i ⊢ (∀ v, (C h).post a i v -∗ Φ v) -∗
      lWP⟨lwpI s J r g, lwpI s J r g⟩ ((C h).call a) @ s; i; E {{ Φ }} :=
  lwp_call (lwp.CallSpec_gen.family tok C) ⟨h, a⟩ hE

/-- **The implementation of a family.** Implementations of the instances with the handles `Rh h`
implement the family with the handles `R`, if `R` and the token of an instance give the handle
of the instance at the mask of a call. -/
theorem lwp.CallSpec_gen.Implements.family {Rh : H → PROP} {X : lwp.Hyp_gen Expr Val PROP}
    (himpl : ∀ h, (C h).Implements s (Rh h) X)
    (hlook : ∀ h a E, (C h).mask a E → R ∗ tok h ⊢ |={E}=> Rh h) :
    (lwp.CallSpec_gen.family tok C).Implements s R X := by
  rintro ⟨h, a⟩ i E hE
  change R ∗ iprop(tok h ∗ (C h).pre X a i) ⊢
    lWP ((C h).call a) @ s; i; E {{ v, (C h).post a i v }}
  iintro ⟨HR, Htok, Hpre⟩
  iapply fupd_lwp
  imod hlook h a E hE $$ [HR Htok] with HRh
  · isplitl [HR]
    · iexact HR
    · iexact Htok
  imodintro
  iapply himpl h a i E hE
  isplitl [HRh]
  · iexact HRh
  · iexact Hpre

/-! ## Running after a step -/

/-- `lWP` with no hypothesis usable at once is one step into `lWP` at the guarded hypothesis
(`Lattice.gpaco_bot_eq_step`, by the weak compatibility of the closure). -/
theorem lwp_bot_unfold :
    lWP⟨⊥, g⟩ e @ s; i; E {{ Φ }} ⊣⊢
      lwp.pre s (fun i E e Φ => lWP⟨g, g⟩ e @ s; i; E {{ Φ }}) i E e Φ :=
  BIBase.BiEntails.of_eq <| congrFun (Lattice.gpaco_bot_eq_step (lwp.Internal.pre'_mono s)
    (lwp.clo_wcompatible s)) (i, E, e, Φ)

/-- A step at the mask `E'` is a step at a larger mask `E`: the names of `E` outside `E'` are
closed around it. -/
theorem lwp.step_mask_mono (hE : E' ⊆ E) {ν : Expr → Nat → List Expr → PROP} :
    lwp.step s i E' e ν ⊢ lwp.step s i E e ν := by
  unfold lwp.step
  iintro H %K %h %n %σ₁ %tp %hK %hi Hσ
  imod fupd_mask_subseteq hE with Hclose
  imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es %e₂ %σ₂ %efs %hstep
  ispecialize H $$ %es %e₂ %σ₂ %efs %hstep
  iapply mprog_wand $$ [Hclose] H
  iintro H
  iapply mphys_wand $$ [Hclose] H
  iintro H
  iapply mupdBase_wand $$ [Hclose] H
  iintro H
  imod H with ⟨Hσ, H⟩
  imod Hclose
  imodintro
  iframe Hσ
  iexact H

end Lwp

end Lantana
