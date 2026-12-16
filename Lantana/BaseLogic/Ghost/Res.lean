/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Prelude.GenMap
public import Iris.Algebra.Functions
public import Iris.Algebra.ULift
public import Iris.Algebra.IProp

/-! # Ghost resources of discrete cameras

A ghost signature `G : GSig` gives a discrete camera `(G τ).car` at each index `τ`; the ghost
resource `GRes G` holds, at each index, a finite map from ghost names to elements of its camera.
`ElemG G A` places the camera `A` at an index of `G`, up to isomorphism (`ElemG.ofEq`,
`ElemG.ofEqLift` for a camera of a lower universe). `iSingleton G γ a` is the resource that owns
`a` at the name `γ`; its laws (composition, validity, updates, allocation) are stated here. -/

@[expose] public section

namespace Lantana.Ghost
open Iris ORA

universe u v w

/-! ## Ghost signatures and their resources -/

/-- A discrete camera of a ghost signature. -/
structure GCamera where
  /-- The carrier of the camera. -/
  car : Type u
  [cmra : CMRA car]
  [discrete : ORA.Discrete car]

attribute [instance] GCamera.cmra GCamera.discrete

/-- A ghost signature: a discrete camera at each index. -/
abbrev GSig := GType → GCamera.{u}

/-- The ghost resources of a signature: at each index, a finite map from ghost names to elements
of the camera of the index. -/
abbrev GRes (G : GSig.{u}) : Type u := (τ : GType) → GenMap (G τ).car

example (G : GSig.{u}) : UCMRA (GRes G) := inferInstance
example (G : GSig.{u}) : ORA.Discrete (GRes G) := inferInstance

/-! ## Cameras in a signature -/

/-- The camera `A` is at the index `τ` of the signature `G`, up to isomorphism. The camera of the
index need not be `A`: it is `ULift A` for a camera in a lower universe (`ElemG.ofEqLift`). -/
class ElemG (G : GSig.{u}) (A : Type v) [ORA A] where
  τ : GType
  bundleC : A -C> (G τ).car
  unbundleC : (G τ).car -C> A
  bundleC_unbundleC (x : (G τ).car) : bundleC (unbundleC x) = x
  unbundleC_bundleC (x : A) : unbundleC (bundleC x) = x

namespace ElemG

/-- The identity of a camera, as a morphism to the camera of an equal index. -/
def homOfEq {A : Type u} [CMRA A] [ORA.Discrete A] {X : GCamera.{u}} (h : X = ⟨A⟩) :
    A -C> X.car := by
  subst h; exact ORA.Hom.id

/-- The identity of a camera, as a morphism from the camera of an equal index. -/
def homOfEq' {A : Type u} [CMRA A] [ORA.Discrete A] {X : GCamera.{u}} (h : X = ⟨A⟩) :
    X.car -C> A := by
  subst h; exact ORA.Hom.id

theorem homOfEq_homOfEq' {A : Type u} [CMRA A] [ORA.Discrete A] {X : GCamera.{u}}
    (h : X = ⟨A⟩) (x : X.car) : homOfEq h (homOfEq' h x) = x := by
  subst h; rfl

theorem homOfEq'_homOfEq {A : Type u} [CMRA A] [ORA.Discrete A] {X : GCamera.{u}}
    (h : X = ⟨A⟩) (x : A) : homOfEq' h (homOfEq h x) = x := by
  subst h; rfl

variable {G : GSig.{u}}

/-- The camera `A` is the camera of the index `τ`. -/
@[instance_reducible] def ofEq {A : Type u} [CMRA A] [ORA.Discrete A] (τ : GType)
    (h : G τ = ⟨A⟩) : ElemG G A where
  τ := τ
  bundleC := homOfEq h
  unbundleC := homOfEq' h
  bundleC_unbundleC := homOfEq_homOfEq' h
  unbundleC_bundleC := homOfEq'_homOfEq h

/-- The camera `A` is wherever its lift is. -/
@[instance_reducible] def ofLift {A : Type v} [ORA A] (E : ElemG G (ULift.{w} A)) : ElemG G A where
  τ := E.τ
  bundleC := E.bundleC.comp ULift.upC
  unbundleC := ULift.downC.comp E.unbundleC
  bundleC_unbundleC x := E.bundleC_unbundleC x
  unbundleC_bundleC x := congrArg ULift.down (E.unbundleC_bundleC ⟨x⟩)

/-- The camera `A`, of a lower universe, is lifted at the index `τ`. -/
@[instance_reducible] def ofEqLift {G : GSig.{max v u}} {A : Type v} [CMRA A] [ORA.Discrete A]
    (τ : GType) (h : G τ = ⟨ULift.{u} A⟩) : ElemG G A :=
  ofLift (@ofEq G (ULift.{u} A) _ _ τ h)

variable {A : Type v} [ORA A] [E : ElemG G A]

theorem bundleC_op (a₁ a₂ : A) : E.bundleC (a₁ • a₂) = E.bundleC a₁ • E.bundleC a₂ :=
  E.bundleC.op a₁ a₂

theorem bundleC_validN_iff {n : SI} {a : A} : ✓{n} E.bundleC a ↔ ✓{n} a :=
  ⟨fun h => E.unbundleC_bundleC a ▸ E.unbundleC.validN h, E.bundleC.validN⟩

theorem bundleC_valid_iff {a : A} : ✓ E.bundleC a ↔ ✓ a := by
  rw [valid_iff_validN, valid_iff_validN]
  exact forall_congr' fun _ => bundleC_validN_iff

instance bundleC_coreId {a : A} [CoreId a] : CoreId (E.bundleC a) where
  core_id := by rw [← E.bundleC.pcore, CoreId.core_id]; rfl

instance bundleC_isUnit {ε : A} [hε : IsUnit ε] : IsUnit (E.bundleC ε) where
  unit_valid := bundleC_valid_iff.mpr hε.unit_valid
  unit_left_id {x} := by
    rw [← E.bundleC_unbundleC x, ← bundleC_op, hε.unit_left_id]
  pcore_unit := by rw [← E.bundleC.pcore, hε.pcore_unit]; rfl

theorem bundleC_updateP {a : A} {P : A → Prop} (h : a ~~>: P) :
    E.bundleC a ~~>: fun y => ∃ a', y = E.bundleC a' ∧ P a' :=
  UpdateP.iso' (f := E.unbundleC) (g := E.bundleC) E.bundleC_unbundleC bundleC_op
    (fun _ _ => bundleC_validN_iff) h

end ElemG

/-! ## The resource of one name -/

section iSingleton

variable (G : GSig.{u}) {A : Type v} [ORA A] [E : ElemG G A]

/-- The resource that owns `a` at the name `γ`, at the index of its camera. -/
def iSingleton (γ : GName) (a : A) : GRes G :=
  discreteFunSingleton E.τ (GenMap.singleton γ (E.bundleC a))

variable {G} {γ : GName}

theorem iSingleton_op (a₁ a₂ : A) :
    iSingleton G γ a₁ • iSingleton G γ a₂ = iSingleton G γ (a₁ • a₂) := by
  rw [iSingleton, iSingleton, iSingleton, discreteFunSingleton_op_eq,
    Iris.GenMap.singleton_map_op, ElemG.bundleC_op]

theorem iSingleton_valid_iff {a : A} : ✓ iSingleton G γ a ↔ ✓ a := by
  rw [iSingleton, discreteFunSingleton_valid_iff, GenMap.singleton_valid_iff,
    ElemG.bundleC_valid_iff]

instance iSingleton_coreId {a : A} [CoreId a] : CoreId (iSingleton G γ a) := by
  unfold iSingleton; infer_instance

theorem iSingleton_ord_mono {a₁ a₂ : A} (h : a₂ ≼ₒ a₁) :
    iSingleton G γ a₂ ≼ₒ iSingleton G γ a₁ := by
  intro τ
  unfold iSingleton
  by_cases hτ : E.τ = τ
  · subst hτ
    rw [discreteFunSingleton_self, discreteFunSingleton_self]
    exact Iris.GenMap.singleton_ord_mono _ (E.bundleC.mono_ord h)
  · rw [discreteFunSingleton_of_ne _ hτ, discreteFunSingleton_of_ne _ hτ]
    exact ord_refl _

theorem iSingleton_updateP {a : A} {P : A → Prop} (h : a ~~>: P) :
    iSingleton G γ a ~~>: fun y => ∃ a', y = iSingleton G γ a' ∧ P a' :=
  discreteFunSingleton_updateP _ (GenMap.singleton_updateP (ElemG.bundleC_updateP h))
    fun _ ⟨_, e, a', e', ha'⟩ => ⟨a', by rw [iSingleton, e, e'], ha'⟩

/-- Allocation of a fresh name satisfying `P`, holding a valid element. -/
theorem iSingleton_alloc_updateP {f : GName → A} {P : GName → Prop}
    (HP : ∀ N, ∃ k, N ≤ k ∧ P k) (Hf : ∀ γ, P γ → ✓ f γ) :
    (UORA.unit : GRes G) ~~>: fun y => ∃ γ, P γ ∧ y = iSingleton G γ (f γ) := by
  rw [← discreteFunSingleton_unit_eq E.τ]
  refine discreteFunSingleton_updateP _
    (GenMap.alloc_updateP_strong_dep (f := fun γ => E.bundleC (f γ)) HP
      fun γ hγ => ElemG.bundleC_valid_iff.mpr (Hf γ hγ))
    fun _ ⟨γ, hγ, e⟩ => ⟨γ, hγ, by rw [iSingleton, e]⟩

theorem unit_update_iSingleton {ε : A} [IsUnit ε] :
    (UORA.unit : GRes G) ~~> iSingleton G γ ε := by
  rw [← discreteFunSingleton_unit_eq E.τ]
  exact Update.of_updateP <| discreteFunSingleton_updateP _
    (UpdateP.of_update GenMap.unit_update_singleton) fun _ e => by rw [iSingleton, e]

end iSingleton

end Lantana.Ghost
