import NoStepIndex.Program.WeakestPre
import NoStepIndex.Inv.WorldOrder

/-! # Composition of weakest preconditions

Besides the mask, the weakest precondition `pwp S d J X E e Φ`
(`NoStepIndex/Program/WeakestPre.lean`) has three parameters that describe the context of the
program: the domain `S` of the invariant names that it may use and the decoder `d` that reads
their labels (together, the *world*), and the interface `J` of the operations that it uses
without implementing them. This file gives the composition rules for the three parameters. A
client that verifies its program against a composable interface gets them all.

## The orders

* *Interfaces* form a lattice: `J ≤ J'` when every operation of `J` is one of `J'`, for every
  family of continuations (`Iface.le_refl`, `Iface.le_trans`); the least interface is the empty
  interface `∅` (`Iface.empty_le`) and the join is the union `∪` (`Iface.le_union_left`,
  `Iface.le_union_right`, `Iface.union_le`). The interface of every call specification is
  composable (`Iface.Composable`, `CallSpec.composable_iface`), so are `∅` and the union of two
  composable interfaces (`Iface.composable_empty`, `Iface.composable_union`), and other
  interfaces can be (the context store of the kernel, `Examples/Kernel/Store.lean`). That an
  interface is contained in a tree of unions is found by instance search (`Iface.Sub`).
* *Worlds* are ordered by extension (`SubWorld`, `NoStepIndex/Inv/WorldOrder.lean`): the domain
  grows and every masked update of the smaller world is one of the larger. Decoders that agree
  on the labels admitted by the names of the domain (`DecAgree`) extend each other.
* *Masks* are ordered by inclusion.

## The one monotonicity theorem

Against a composable interface, a specification proved in a world, against an interface, at a
mask and at a coinduction hypothesis, is one in every larger world, against every larger
interface, at every larger mask and at every hypothesis that contains the first at every larger
mask (`pwp_weaken_hyp`, the joint monotonicity `pwp_mono_world` for extensions of worlds); from
the empty hypothesis, at every hypothesis (`pwp_weaken`). Its forms: with containment found by
instance search (`pwp_sub`) and with a postcondition weakened by a wand (`pwp_weaken_wand`).
Between decoders that agree on the labels admitted by the names of the domain the weakest
precondition is the same, against every interface and at every hypothesis
(`pwp_congr_dec_hyp`, by a coinduction that changes the decoder alone; `pwp_congr_dec` at the
empty hypothesis).
The interface alone grows in the same world, at every hypothesis and for every interface,
composable or not (`pwp_sub_iface`).

## Call specifications

Call specifications (`CallSpec`) have an empty specification and unions (`spec₁ ∨ spec₂`); the
interface of the empty specification is the empty interface and the interface of a union is the
union of the interfaces (`CallSpec.iface_empty`, `CallSpec.iface_union`, so `pwp_iface_empty`,
`pwp_iface_union`). A call specification is *first order* (`CallSpec.FirstOrder`) when it does
not read the family of weakest preconditions: it takes no callback. A call of `C` is an
operation of every interface that contains `C.iface` (`CallSpec.pwp_call_le`,
`CallSpec.pwp_call_sub`).

## The algebra of implementations

`C.Impl S d J T R J'` says that the persistent handles `R` of the invariants named in `T`
implement the calls of `C` that clients over `S` against `J` make: each call runs over `S ∪ T`
at the mask `E ∪ T`, against the residual interface `J'`, with the linked family under
evaluation contexts (`linkedCtx`) as its coinduction hypothesis (the obligation of
`CallSpec.pwp_link_call_ctx`). An implementation may run client code, a callback it was given
or one it took out of an invariant, under an evaluation context of its own and continue
afterwards; an obligation proved with the linked family `linked`, which runs client code in tail
position, is an implementation (`Impl.of_linked`). `C.Implements S d J T₀ R₀ J'` says the same
in every larger linking context: for every set of names `T ⊇ T₀` and all persistent handles `R`
that give `R₀`. Implementations compose:

* the implementations of a union are the unions of implementations (`Implements.union`), with
  the union of the names and the conjunction of the handles; implementations of two
  specifications with the same names and the same handles are one of their union, with those
  names and handles (`Implements.union_shared`);
* a first-order specification passes through a link untouched (`Implements.pass`): its calls are
  issued again against the residual interface, at the larger mask;
* a specification with callbacks passes through a link as its *shift* (`CallSpec.Shift`): the
  calls of `C` by clients over `S` are calls of a specification `C'` in the linked world, at the
  mask `E ∪ T`, with the callbacks in the linked family under evaluation contexts; `R`
  implements `C` by issuing the calls of `C'` again, against a residual interface that contains
  `C'.iface` (`Impl.of_shift`). A first-order specification shifts to itself
  (`Shift.of_firstOrder`), the shifts of two specifications give a shift of their union
  (`Shift.union`), and in one linking context the implementations of a union are the unions of
  implementations (`Impl.union`);
* the empty specification has every implementation (`Implements.empty`), implementations are
  monotone in the names, the handles and the residual interface (`Implements.mono`), and they
  only depend on the client interface up to equivalence (`Implements.congr_client`, and in one
  linking context `Impl.congr_client`, `Shift.congr_client`); the linked family under evaluation
  contexts is monotone in both interfaces (`linkedCtx_mono_iface`, `linkedCtx_mono_residual`);
* closed programs that implement the calls over `S ∪ T₀` at the mask `E ∪ T₀` are an
  implementation in every larger linking context, against every residual interface
  (`Implements.of_closed`).

Linking an implementation is `CallSpec.pwp_link_implements`, through
`CallSpec.pwp_link_call_ctx`. With the algebra it gives partial linking, in which a first-order
part of the interface remains (`CallSpec.pwp_link_residual`) or a part with callbacks remains
shifted (`CallSpec.pwp_link_residual_shift`), and the simultaneous linking of two
implementations whose callbacks may use both (`CallSpec.pwp_link_union`); all also for a client
interface written as the union of the two interfaces (`CallSpec.pwp_link_residual_iface_union`,
`CallSpec.pwp_link_residual_shift_iface_union`, `CallSpec.pwp_link_union_iface_union`). A library
that stores callbacks (the task queue) and one that runs callbacks under its own evaluation
context (`withLock`) are linked together in this way in `Examples/TaskQueueWithLock.lean`.

## What the layer does not give

* The decoder cannot vary monotonically, since it occurs on both sides of every masked update.
  The rule for it is agreement on the labels that the names of the domain admit (`DecAgree`,
  `pwp_congr_dec_hyp`); libraries with labels of their own compose by being parametric in the
  ambient signature (`NoStepIndex/Tower/Signature.lean`).
* An implementation is stated for one client domain `S`. A client over a smaller domain is first
  weakened to `S` (`pwp_weaken`).
* Libraries that take callbacks and store them at the same rank are linked simultaneously
  (`CallSpec.pwp_link_union`). One after the other is possible when the callbacks shift
  (`CallSpec.Shift`, `CallSpec.pwp_link_residual_shift`).
* The total weakest precondition `twp` has no interface. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)

/-! ## The lattice of interfaces -/

namespace Iface

variable {PROP : Type _} [BI PROP] {Nm Expr Val : Type _}
  {J J' J₁ J₂ J₃ J₁' J₂' : Iface PROP Nm Expr Val}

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

/-- The union of interfaces is monotone. -/
theorem union_mono (h₁ : J₁ ≤ J₁') (h₂ : J₂ ≤ J₂') : J₁ ∪ J₂ ≤ J₁' ∪ J₂' :=
  union_le (le_trans h₁ le_union_left) (le_trans h₂ le_union_right)

/-- The interface `J` is contained in the interface `J'`, found by instance search in a tree of
unions: every interface is contained in itself (`Sub.refl`), an interface contained in one side
of a union is contained in the union (`Sub.left`, `Sub.right`), a union is contained in an
interface that contains both sides (`Sub.union`), and the empty interface is contained in every
interface (`Sub.ofEmpty`). So `Iface.Sub J₂ (J₁ ∪ (J₂ ∪ J₃))` is found. -/
class Sub (J J' : Iface PROP Nm Expr Val) : Prop where
  /-- The containment. -/
  le : J ≤ J'

namespace Sub

/-- Every interface is contained in itself. -/
instance refl (J : Iface PROP Nm Expr Val) : Sub J J :=
  ⟨le_refl J⟩

/-- An interface contained in the left side of a union is contained in the union. -/
instance left [h : Sub J J₁] : Sub J (J₁ ∪ J₂) :=
  ⟨le_trans h.le le_union_left⟩

/-- An interface contained in the right side of a union is contained in the union. -/
instance right [h : Sub J J₂] : Sub J (J₁ ∪ J₂) :=
  ⟨le_trans h.le le_union_right⟩

/-- A union of two interfaces contained in an interface is contained in it. -/
instance union [h₁ : Sub J₁ J] [h₂ : Sub J₂ J] : Sub (J₁ ∪ J₂) J :=
  ⟨union_le h₁.le h₂.le⟩

/-- The empty interface is contained in every interface. -/
instance (priority := low) ofEmpty (J : Iface PROP Nm Expr Val) : Sub ∅ J :=
  ⟨empty_le J⟩

/-- Instance search in a tree of unions: a leaf, a union of leaves in another order, and the
empty interface. -/
example : Sub J₂ (J₁ ∪ (J₂ ∪ J₃)) ∧ Sub (J₃ ∪ J₁) ((J₁ ∪ J₂) ∪ J₃) ∧ Sub ∅ J₁ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end Sub

end Iface

/-! ## The algebra of call specifications -/

namespace CallSpec

section algebra

variable {PROP : Type _} [BI PROP] {Nm Expr State Obs Val : Type _}
  [Language Expr State Obs Val]

/-- The empty call specification: no call. -/
instance : EmptyCollection (CallSpec PROP Nm Expr Val) :=
  ⟨{ spec := fun _ _ _ _ => iprop(False)
     mono := fun _ _ _ _ _ _ => .rfl
     wand := fun _ _ _ _ _ => wand_elim false_elim
     not_value := fun _ _ _ _ => false_elim
     mask_mono := fun _ _ _ _ _ _ => .rfl }⟩

/-- The union of two call specifications: the calls of both, a call of the union satisfying
the specification of one of them. -/
instance : Union (CallSpec PROP Nm Expr Val) :=
  ⟨fun C₁ C₂ =>
    { spec := fun W E e Q => iprop(C₁.spec W E e Q ∨ C₂.spec W E e Q)
      mono := fun _ _ h E e Q => or_mono (C₁.mono h E e Q) (C₂.mono h E e Q)
      wand := fun W E e Q Q' =>
        sep_or_right.1.trans (or_mono (C₁.wand W E e Q Q') (C₂.wand W E e Q Q'))
      not_value := fun W E e Q => or_elim (C₁.not_value W E e Q) (C₂.not_value W E e Q)
      mask_mono := fun W E E' e Q h =>
        or_mono (C₁.mask_mono W E E' e Q h) (C₂.mask_mono W E E' e Q h) }⟩

variable {C C₁ C₂ : CallSpec PROP Nm Expr Val} {W : NSet Nm × Expr × (Val → PROP) → PROP}
  {E : NSet Nm} {e : Expr} {Q : Val → PROP}

/-- The empty call specification holds of no call. -/
theorem empty_spec : (∅ : CallSpec PROP Nm Expr Val).spec W E e Q = iprop(False) :=
  rfl

/-- A call of the union of two call specifications satisfies one of them. -/
theorem union_spec : (C₁ ∪ C₂).spec W E e Q = iprop(C₁.spec W E e Q ∨ C₂.spec W E e Q) :=
  rfl

/-- The interface of the empty call specification is the empty interface. -/
theorem iface_empty {a : NSet Nm × Expr × (Val → PROP)} :
    (∅ : CallSpec PROP Nm Expr Val).iface W a ⊣⊢ (∅ : Iface PROP Nm Expr Val) W a :=
  ⟨exists_elim fun _ => exists_elim fun _ => sep_false.1, false_elim⟩

/-- The interface of the union of two call specifications is the union of their interfaces. -/
theorem iface_union {a : NSet Nm × Expr × (Val → PROP)} :
    (C₁ ∪ C₂).iface W a ⊣⊢ (C₁.iface ∪ C₂.iface) W a :=
  (exists_congr fun _ => (exists_congr fun _ => sep_or_left).trans or_exists).trans or_exists

/-- The interface of the empty call specification is below the empty interface. -/
theorem iface_empty_le : (∅ : CallSpec PROP Nm Expr Val).iface ≤ ∅ :=
  fun _ _ => iface_empty.1

/-- The interface of a union of call specifications is below the union of the interfaces. -/
theorem iface_union_le : (C₁ ∪ C₂).iface ≤ C₁.iface ∪ C₂.iface :=
  fun _ _ => iface_union.1

/-- The union of the interfaces of two call specifications is below the interface of their
union. -/
theorem union_iface_le : C₁.iface ∪ C₂.iface ≤ (C₁ ∪ C₂).iface :=
  fun _ _ => iface_union.2

/-- The interface of a call specification is contained in the interface of a union with it, on
the left. -/
theorem iface_le_union_left : C₁.iface ≤ (C₁ ∪ C₂).iface :=
  Iface.le_trans Iface.le_union_left union_iface_le

/-- The interface of a call specification is contained in the interface of a union with it, on
the right. -/
theorem iface_le_union_right : C₂.iface ≤ (C₁ ∪ C₂).iface :=
  Iface.le_trans Iface.le_union_right union_iface_le

/-- An interface contained in the union of the interfaces of two call specifications is
contained in the interface of their union. -/
instance sub_iface_union {J : Iface PROP Nm Expr Val} [h : Iface.Sub J (C₁.iface ∪ C₂.iface)] :
    Iface.Sub J (C₁ ∪ C₂).iface :=
  ⟨Iface.le_trans h.le union_iface_le⟩

/-- The interface of the union of two call specifications is contained in an interface that
contains the union of their interfaces. -/
instance iface_union_sub {J : Iface PROP Nm Expr Val} [h : Iface.Sub (C₁.iface ∪ C₂.iface) J] :
    Iface.Sub (C₁ ∪ C₂).iface J :=
  ⟨Iface.le_trans iface_union_le h.le⟩

/-- A *first-order* call specification: it does not read the family of weakest preconditions,
so it takes no callback. -/
class FirstOrder (C : CallSpec PROP Nm Expr Val) : Prop where
  /-- The specification holds at every family once it holds at one. -/
  indep : ∀ (W W' : NSet Nm × Expr × (Val → PROP) → PROP) E e Q, C.spec W E e Q ⊢ C.spec W' E e Q

/-- The empty call specification is first order. -/
instance firstOrder_empty : (∅ : CallSpec PROP Nm Expr Val).FirstOrder :=
  ⟨fun _ _ _ _ _ => .rfl⟩

/-- The union of two first-order call specifications is first order. -/
instance firstOrder_union [h₁ : C₁.FirstOrder] [h₂ : C₂.FirstOrder] : (C₁ ∪ C₂).FirstOrder :=
  ⟨fun W W' E e Q => or_mono (h₁.indep W W' E e Q) (h₂.indep W W' E e Q)⟩

/-- Instance search through the interfaces of unions of call specifications, in both
positions, and through unions of interfaces. -/
example {C₃ : CallSpec PROP Nm Expr Val} :
    Iface.Sub C₂.iface (C₁ ∪ (C₂ ∪ C₃)).iface ∧
      Iface.Sub (C₁ ∪ C₃).iface (C₁.iface ∪ (C₂.iface ∪ C₃.iface)) ∧
      Iface.Sub (C₃ ∪ C₁).iface ((C₁ ∪ C₂) ∪ C₃).iface ∧
      Iface.Sub (C₁.iface ∪ C₂.iface) (C₁ ∪ C₂).iface :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end algebra

end CallSpec

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

/-! ## Monotonicity in the world, the interface and the mask -/

section world

variable {S S' : NSet Nm} {d d' : K → PROP} {J J' : Iface PROP Nm Expr Val} [J.Composable]
  {X : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr} {Φ Ψ : Val → PROP}

/-- A specification proved in a world is one in every larger world: against a composable
interface, a weakest precondition at the empty hypothesis is one in every extension of the
world, against every larger interface, at every larger mask and at every hypothesis. -/
theorem pwp_weaken (hw : SubWorld S d S' d') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ⊢ pwp S' d' J' X E' e Φ :=
  pwp_mono_world hw.subset hw.fupd_le hJ (fun _ _ _ _ _ => false_elim) hE

/-- `pwp_weaken` with the postcondition weakened by a wand. -/
theorem pwp_weaken_wand (hw : SubWorld S d S' d') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp S' d' J' X E' e Ψ :=
  pwp_wand.trans (pwp_weaken hw hJ hE)

/-- `pwp_weaken` for an interface contained in the other, found by instance search. -/
theorem pwp_sub [Iface.Sub J J'] (hw : SubWorld S d S' d') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ⊢ pwp S' d' J' X E' e Φ :=
  pwp_weaken hw Iface.Sub.le hE

omit [BIAffine PROP] [J.Composable] in
/-- Weakening of the interface alone, to an interface that contains it, found by instance
search: in the same world, at the same mask and at every hypothesis, for every interface, with no
composability needed (`pwp_mono_iface`). -/
theorem pwp_sub_iface [Iface.Sub J J'] : pwp S d J X E e Φ ⊢ pwp S d J' X E e Φ :=
  pwp_mono_iface Iface.Sub.le

/-- Against a composable interface, the weakest precondition over `S` depends on the decoder
only at the labels admitted by the names of `S`. `pwp_congr_dec_hyp` states this for every
interface and every hypothesis. -/
theorem pwp_congr_dec (h : DecAgree S d d') : pwp S d J ⊥ E e Φ ⊣⊢ pwp S d' J ⊥ E e Φ :=
  ⟨pwp_weaken (.of_decAgree h) (Iface.le_refl J) (NSet.Subset.refl E),
    pwp_weaken (.of_decAgree h.symm) (Iface.le_refl J) (NSet.Subset.refl E)⟩

/-- `pwp_weaken` at any hypothesis: against a composable interface, a weakest precondition with
the hypothesis `X` is one in every extension of the world, against every larger interface, at
every larger mask, with every hypothesis `X'` that contains `X` at every larger mask. -/
theorem pwp_weaken_hyp {X' : NSet Nm × Expr × (Val → PROP) → PROP} (hw : SubWorld S d S' d')
    (hJ : J ≤ J') (hX : ∀ E E' e Φ, NSet.Subset E E' → X (E, e, Φ) ⊢ X' (E', e, Φ))
    (hE : NSet.Subset E E') : pwp S d J X E e Φ ⊢ pwp S' d' J' X' E' e Φ :=
  pwp_mono_world hw.subset hw.fupd_le hJ hX hE

omit [J.Composable] in
/-- The weakest precondition over `S` depends on the decoder only at the labels admitted by the
names of `S`, against every interface and at every hypothesis: the decoder occurs only in the
masked updates over `S`, which decoders that agree there make equivalent (`fupd_congr_on`).
`pwp_congr_dec` is the case of a composable interface at the empty hypothesis. -/
theorem pwp_congr_dec_hyp (h : DecAgree S d d') : pwp S d J X E e Φ ⊣⊢ pwp S d' J X E e Φ := by
  have key : ∀ {d₁ d₂ : K → PROP}, DecAgree S d₁ d₂ → ∀ E e Φ,
      pwp S d₁ J X E e Φ ⊢ pwp S d₂ J X E e Φ := by
    intro d₁ d₂ h E e Φ
    refine pwp_coind (Y := fun a => pwp S d₁ J X a.1 a.2.1 a.2.2) fun ⟨E, e, Φ⟩ => ?_
    refine pwp_unfold.1.trans ((fupd_congr_on h).1.trans (fupd_mono (or_mono ?_ ?_)))
    · exact wpPre_mono_world (fun _ _ _ => (fupd_congr_on h).1) (NSet.Subset.refl E)
        (fun _ _ => or_mono .rfl or_intro_l) (fun _ _ => or_mono .rfl or_intro_l)
    · exact J.mono (fun _ => or_mono .rfl or_intro_l) _
  exact ⟨key h E e Φ, key h.symm E e Φ⟩

end world

/-! ## Calls against an ambient interface -/

namespace CallSpec

variable {S : NSet Nm} {d : K → PROP} {C C₁ C₂ : CallSpec PROP Nm Expr Val}
  {J : Iface PROP Nm Expr Val} {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
  {e : Expr} {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- The interface of the empty call specification and the empty interface give the same weakest
precondition. -/
theorem pwp_iface_empty :
    pwp S d (∅ : CallSpec PROP Nm Expr Val).iface X E e Φ ⊣⊢ pwp S d ∅ X E e Φ :=
  ⟨pwp_mono_iface iface_empty_le, pwp_of_empty⟩

omit [BIAffine PROP] in
/-- The interface of a union of call specifications and the union of their interfaces give the
same weakest precondition. -/
theorem pwp_iface_union :
    pwp S d (C₁ ∪ C₂).iface X E e Φ ⊣⊢ pwp S d (C₁.iface ∪ C₂.iface) X E e Φ :=
  ⟨pwp_mono_iface iface_union_le, pwp_mono_iface union_iface_le⟩

omit [BIAffine PROP] in
/-- The rule of a call against an interface that contains the interface of the call
specification: a call that satisfies the specification with the postcondition `Φ` satisfies
`pwp`; the weakest preconditions that the specification mentions may be the coinduction
hypothesis. -/
theorem pwp_call_le (h : C.iface ≤ J) :
    C.spec (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) E e Φ ⊢ pwp S d J X E e Φ :=
  (C.mono_post fun _ => pwp_value.trans or_intro_r).trans <|
    (iface_intro (W := fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2))).trans <|
      (h _ _).trans iface_pwp

omit [BIAffine PROP] in
/-- `pwp_call_le` at the empty hypothesis. -/
theorem pwp_call_le_bot (h : C.iface ≤ J) :
    C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Φ ⊢ pwp S d J ⊥ E e Φ :=
  (C.mono (fun _ => or_intro_r) _ _ _).trans (pwp_call_le h)

omit [BIAffine PROP] in
/-- The rule of a call against an ambient interface that contains the interface of the call
specification, found by instance search. -/
theorem pwp_call_sub [Iface.Sub C.iface J] :
    C.spec (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) E e Φ ⊢ pwp S d J X E e Φ :=
  pwp_call_le Iface.Sub.le

omit [BIAffine PROP] in
/-- `pwp_call_sub` at the empty hypothesis. -/
theorem pwp_call_sub_bot [Iface.Sub C.iface J] :
    C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Φ ⊢ pwp S d J ⊥ E e Φ :=
  pwp_call_le_bot Iface.Sub.le

omit [BIAffine PROP] in
/-- A call of one of two call specifications against the interface of their union and against
the union of their interfaces. -/
example {C₃ : CallSpec PROP Nm Expr Val} :
    (C₂.spec (fun a => pwp S d (C₁ ∪ (C₂ ∪ C₃)).iface ⊥ a.1 a.2.1 a.2.2) E e Φ ⊢
      pwp S d (C₁ ∪ (C₂ ∪ C₃)).iface ⊥ E e Φ) ∧
    (C₂.spec (fun a => pwp S d (C₁.iface ∪ C₂.iface) ⊥ a.1 a.2.1 a.2.2) E e Φ ⊢
      pwp S d (C₁.iface ∪ C₂.iface) ⊥ E e Φ) :=
  ⟨pwp_call_sub_bot, pwp_call_sub_bot⟩

end CallSpec

/-! ## Implementations -/

omit [BIAffine PROP] in
/-- The linked family is monotone in the client interface. -/
theorem linked_mono_iface {S T : NSet Nm} {d : K → PROP} {J J' : Iface PROP Nm Expr Val}
    {R : PROP} {a : NSet Nm × Expr × (Val → PROP)} (h : J ≤ J') :
    linked S d J T R a ⊢ linked S d J' T R a :=
  exists_mono fun _ => sep_mono_right (sep_mono_right (pwp_mono_iface h))

namespace CallSpec

/-- The handles `R` of the invariants named in `T` implement the calls of `C` made by clients
over `S` against `J`: each call runs over `S ∪ T` at the mask `E ∪ T`, against `J'`, with the
linked family under evaluation contexts as its coinduction hypothesis (the obligation of
`CallSpec.pwp_link_call_ctx`). The implementation may run client code (a callback) in tail
position or under an evaluation context of its own, with a continuation. -/
def Impl (C : CallSpec PROP Nm Expr Val) (S : NSet Nm) (d : K → PROP)
    (J : Iface PROP Nm Expr Val) (T : NSet Nm) (R : PROP) (J' : Iface PROP Nm Expr Val) :
    Prop :=
  ∀ E e Q, NSet.Disjoint E T →
    R ∗ C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      pwp (NSet.union S T) d J' (linkedCtx S d J T R J') (NSet.union E T) e Q

/-- An implementation of the calls of `C` with its own names `T₀` and its own handles `R₀`,
usable in every larger linking context: for every set of names `T ⊇ T₀` and all persistent
handles `R` that give `R₀`. -/
def Implements (C : CallSpec PROP Nm Expr Val) (S : NSet Nm) (d : K → PROP)
    (J : Iface PROP Nm Expr Val) (T₀ : NSet Nm) (R₀ : PROP) (J' : Iface PROP Nm Expr Val) :
    Prop :=
  ∀ (T : NSet Nm) (R : PROP), Persistent R → NSet.Subset T₀ T → (R ⊢ R₀) → C.Impl S d J T R J'

variable {S : NSet Nm} {d : K → PROP} {C C₁ C₂ : CallSpec PROP Nm Expr Val}
  {J J₁ J₂ J' J'' : Iface PROP Nm Expr Val} {T T₀ T₁ T₂ : NSet Nm} {R R₀ R₁ R₂ : PROP}
  {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- An obligation proved with the linked family `linked` as the coinduction hypothesis (the
implementation runs client code only in tail position) is an implementation. -/
theorem Impl.of_linked
    (h : ∀ E e Q, NSet.Disjoint E T →
      R ∗ C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        pwp (NSet.union S T) d J' (linked S d J T R) (NSet.union E T) e Q) :
    C.Impl S d J T R J' :=
  fun E e Q hE => (h E e Q hE).trans (pwp_mono_hyp fun _ => linked_linkedCtx)

/-- The implementations of a union are the unions of implementations: the names are joined and
the handles conjoined. -/
theorem Implements.union (h₁ : C₁.Implements S d J T₁ R₁ J')
    (h₂ : C₂.Implements S d J T₂ R₂ J') :
    (C₁ ∪ C₂).Implements S d J (NSet.union T₁ T₂) iprop(R₁ ∗ R₂) J' := by
  intro T R hR hT hRR E e Q hE
  refine sep_or_left.1.trans (or_elim ?_ ?_)
  · exact h₁ T R hR (fun k hk => hT k (Or.inl hk)) (hRR.trans sep_elim_left) E e Q hE
  · exact h₂ T R hR (fun k hk => hT k (Or.inr hk)) (hRR.trans sep_elim_right) E e Q hE

omit [BIAffine PROP] in
/-- Implementations of two call specifications with the same names and the same handles are an
implementation of their union, with those names and handles. -/
theorem Implements.union_shared (h₁ : C₁.Implements S d J T₀ R₀ J')
    (h₂ : C₂.Implements S d J T₀ R₀ J') : (C₁ ∪ C₂).Implements S d J T₀ R₀ J' :=
  fun T R hR hT hRR E e Q hE => sep_or_left.1.trans
    (or_elim (h₁ T R hR hT hRR E e Q hE) (h₂ T R hR hT hRR E e Q hE))

omit [BIAffine PROP] in
/-- A first-order call specification passes through a link untouched: a call is issued again
against the residual interface, which contains the interface of the specification, at the
larger mask. -/
theorem Implements.pass [C.FirstOrder] (h : C.iface ≤ J') :
    C.Implements S d J NSet.empty iprop(emp) J' :=
  fun T _ _ _ hR E e Q _ =>
    (sep_mono_left hR).trans <| emp_sep.1.trans <| (FirstOrder.indep _ _ E e Q).trans <|
      (C.mask_mono _ E (NSet.union E T) e Q (NSet.subset_union_left E T)).trans (pwp_call_le h)

omit [BIAffine PROP] in
/-- The empty call specification has every implementation. -/
theorem Implements.empty : (∅ : CallSpec PROP Nm Expr Val).Implements S d J T₀ R₀ J' :=
  fun _ _ _ _ _ _ _ _ _ => sep_false.1.trans false_elim

omit [BIAffine PROP] in
/-- Implementations are monotone: in a larger set of names, with stronger handles, against a
larger residual interface. -/
theorem Implements.mono (h : C.Implements S d J T₀ R₀ J') (hT : NSet.Subset T₀ T₁)
    (hR : R₁ ⊢ R₀) (hJ : J' ≤ J'') : C.Implements S d J T₁ R₁ J'' :=
  fun T R hp hT' hR' E e Q hE =>
    (h T R hp (hT.trans hT') (hR'.trans hR) E e Q hE).trans <|
      (pwp_mono_iface hJ).trans (pwp_mono_hyp fun _ => linkedCtx_mono_residual hJ)

omit [BIAffine PROP] in
/-- An implementation depends on the client interface only up to equivalence. -/
theorem Implements.congr_client (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ J₁)
    (h : C.Implements S d J₁ T₀ R₀ J') : C.Implements S d J₂ T₀ R₀ J' :=
  fun T R hp hT hR E e Q hE =>
    (sep_mono_right (C.mono (fun _ => pwp_mono_iface h₂) E e Q)).trans <|
      (h T R hp hT hR E e Q hE).trans (pwp_mono_hyp fun _ => linkedCtx_mono_iface h₁)

/-- An implementation by closed programs: if every call of `C` at a mask `E` disjoint from the
names `T₀`, with the handles `R₀`, is a closed weakest precondition over `S ∪ T₀` at the mask
`E ∪ T₀` (against the empty interface, at the empty hypothesis), then `R₀` implements `C` with
the names `T₀`, against every residual interface. The closed weakest preconditions move to every
larger linking context by `pwp_weaken`; such an implementation continues into no callback. -/
theorem Implements.of_closed
    (h : ∀ E e Q, NSet.Disjoint E T₀ →
      R₀ ∗ C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        pwp (NSet.union S T₀) d ∅ ⊥ (NSet.union E T₀) e Q) :
    C.Implements S d J T₀ R₀ J' :=
  fun _ _ _ hT hR E e Q hE =>
    (sep_mono_left hR).trans <| (h E e Q fun k hk hk₀ => hE k hk (hT k hk₀)).trans <|
      pwp_weaken (.of_subset fun k hk => Or.imp id (hT k) hk) (Iface.empty_le J')
        fun k hk => Or.imp id (hT k) hk

/-- Linking an implementation: a weakest precondition against the interface of `C` over `S`,
with the persistent handles `R` of the invariants named in a disjoint set `T`, is one against the
composable residual interface `J'` over `S ∪ T` at the mask `E ∪ T`, if `R` implements `C`. -/
theorem pwp_link_implements [J'.Composable] [Persistent R] (hST : NSet.Disjoint S T)
    (h : C.Implements S d C.iface T R J') (hE : NSet.Disjoint E T) :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  pwp_link_call_ctx hST (h T R inferInstance (NSet.Subset.refl T) .rfl) hE

/-- Partial linking: a weakest precondition against the interface of `C₁ ∪ C₂`, where `R`
implements `C₁` and the first-order `C₂` is contained in the residual interface `J'`, is one
against `J'`. The calls of `C₂` pass through the link. -/
theorem pwp_link_residual [J'.Composable] [Persistent R] [C₂.FirstOrder]
    (hST : NSet.Disjoint S T) (h₁ : C₁.Implements S d (C₁ ∪ C₂).iface T R J')
    (h₂ : C₂.iface ≤ J') (hE : NSet.Disjoint E T) :
    R ∗ pwp S d (C₁ ∪ C₂).iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  pwp_link_implements hST ((h₁.union (Implements.pass h₂)).mono
    (fun _ hk => hk.elim id False.elim) sep_emp.2 (Iface.le_refl J')) hE

/-- Simultaneous linking: a weakest precondition against the interface of `C₁ ∪ C₂`, where
`R₁` implements `C₁` and `R₂` implements `C₂`, both for clients against `C₁ ∪ C₂` (so a callback
may call both), is one against the residual interface `J'` over `S ∪ (T₁ ∪ T₂)`. -/
theorem pwp_link_union [J'.Composable] [Persistent R₁] [Persistent R₂]
    (hST : NSet.Disjoint S (NSet.union T₁ T₂))
    (h₁ : C₁.Implements S d (C₁ ∪ C₂).iface T₁ R₁ J')
    (h₂ : C₂.Implements S d (C₁ ∪ C₂).iface T₂ R₂ J')
    (hE : NSet.Disjoint E (NSet.union T₁ T₂)) :
    iprop(R₁ ∗ R₂) ∗ pwp S d (C₁ ∪ C₂).iface ⊥ E e Φ ⊢
      pwp (NSet.union S (NSet.union T₁ T₂)) d J' ⊥ (NSet.union E (NSet.union T₁ T₂)) e Φ :=
  pwp_link_implements hST (h₁.union h₂) hE

/-- `pwp_link_residual` for a client interface written as the union of the two interfaces. -/
theorem pwp_link_residual_iface_union [J'.Composable] [Persistent R] [C₂.FirstOrder]
    (hST : NSet.Disjoint S T) (h₁ : C₁.Implements S d (C₁.iface ∪ C₂.iface) T R J')
    (h₂ : C₂.iface ≤ J') (hE : NSet.Disjoint E T) :
    R ∗ pwp S d (C₁.iface ∪ C₂.iface) ⊥ E e Φ ⊢
      pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  (sep_mono_right pwp_iface_union.2).trans <| pwp_link_residual hST
    (h₁.congr_client union_iface_le iface_union_le) h₂ hE

/-- `pwp_link_union` for a client interface written as the union of the two interfaces. -/
theorem pwp_link_union_iface_union [J'.Composable] [Persistent R₁] [Persistent R₂]
    (hST : NSet.Disjoint S (NSet.union T₁ T₂))
    (h₁ : C₁.Implements S d (C₁.iface ∪ C₂.iface) T₁ R₁ J')
    (h₂ : C₂.Implements S d (C₁.iface ∪ C₂.iface) T₂ R₂ J')
    (hE : NSet.Disjoint E (NSet.union T₁ T₂)) :
    iprop(R₁ ∗ R₂) ∗ pwp S d (C₁.iface ∪ C₂.iface) ⊥ E e Φ ⊢
      pwp (NSet.union S (NSet.union T₁ T₂)) d J' ⊥ (NSet.union E (NSet.union T₁ T₂)) e Φ :=
  (sep_mono_right pwp_iface_union.2).trans <| pwp_link_union hST
    (h₁.congr_client union_iface_le iface_union_le)
    (h₂.congr_client union_iface_le iface_union_le) hE

/-! ### Shifted call specifications -/

omit [BIAffine PROP] in
/-- The implementation of a union in one linking context is the union of the implementations. -/
theorem Impl.union (h₁ : C₁.Impl S d J T R J') (h₂ : C₂.Impl S d J T R J') :
    (C₁ ∪ C₂).Impl S d J T R J' :=
  fun E e Q hE => sep_or_left.1.trans (or_elim (h₁ E e Q hE) (h₂ E e Q hE))

omit [BIAffine PROP] in
/-- An implementation in one linking context depends on the client interface only up to
equivalence. -/
theorem Impl.congr_client (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ J₁) (h : C.Impl S d J₁ T R J') :
    C.Impl S d J₂ T R J' :=
  fun E e Q hE =>
    (sep_mono_right (C.mono (fun _ => pwp_mono_iface h₂) E e Q)).trans <|
      (h E e Q hE).trans (pwp_mono_hyp fun _ => linkedCtx_mono_iface h₁)

/-- The calls of `C` by clients over `S` against `J` are calls of `C'` in the world linked with
the names `T` and the handles `R`: the call moves to the mask `E ∪ T` and its callbacks move to
the linked family under evaluation contexts, or to weakest preconditions against the residual
interface `J'` with that family as their hypothesis. A specification with callbacks passes
through a link as its shift (`Impl.of_shift`). -/
def Shift (C C' : CallSpec PROP Nm Expr Val) (S : NSet Nm) (d : K → PROP)
    (J : Iface PROP Nm Expr Val) (T : NSet Nm) (R : PROP) (J' : Iface PROP Nm Expr Val) : Prop :=
  ∀ E e Q, NSet.Disjoint E T →
    R ∗ C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      C'.spec (fun a => iprop(linkedCtx S d J T R J' a ∨
        pwp (NSet.union S T) d J' (linkedCtx S d J T R J') a.1 a.2.1 a.2.2)) (NSet.union E T) e Q

variable {C' C₁' C₂' : CallSpec PROP Nm Expr Val}

omit [BIAffine PROP] in
/-- A shifted call specification is implemented by issuing its calls again: if the calls of `C`
shift to calls of `C'` and the residual interface contains the interface of `C'`, then `R`
implements `C`. -/
theorem Impl.of_shift (hs : C.Shift C' S d J T R J') (h : C'.iface ≤ J') :
    C.Impl S d J T R J' :=
  fun E e Q hE => (hs E e Q hE).trans (pwp_call_le h)

/-- A first-order call specification shifts to itself: its calls take no callback, and a call at
the mask `E` is one at the mask `E ∪ T`. -/
theorem Shift.of_firstOrder [C.FirstOrder] : C.Shift C S d J T R J' :=
  fun E e Q _ => sep_elim_right.trans <| (FirstOrder.indep _ _ E e Q).trans <|
    C.mask_mono _ E (NSet.union E T) e Q (NSet.subset_union_left E T)

omit [BIAffine PROP] in
/-- The shifts of two call specifications give a shift of their union. -/
theorem Shift.union (h₁ : C₁.Shift C₁' S d J T R J') (h₂ : C₂.Shift C₂' S d J T R J') :
    (C₁ ∪ C₂).Shift (C₁' ∪ C₂') S d J T R J' :=
  fun E e Q hE => sep_or_left.1.trans (or_mono (h₁ E e Q hE) (h₂ E e Q hE))

omit [BIAffine PROP] in
/-- A shift depends on the client interface only up to equivalence. -/
theorem Shift.congr_client (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ J₁) (h : C.Shift C' S d J₁ T R J') :
    C.Shift C' S d J₂ T R J' :=
  fun E e Q hE =>
    (sep_mono_right (C.mono (fun _ => pwp_mono_iface h₂) E e Q)).trans <|
      (h E e Q hE).trans (C'.mono (fun _ => or_mono (linkedCtx_mono_iface h₁)
        (pwp_mono_hyp fun _ => linkedCtx_mono_iface h₁)) _ _ _)

/-- Partial linking with a shifted residual: a weakest precondition against the interface of
`C₁ ∪ C₂`, where `R` implements `C₁` and the calls of `C₂` shift to calls of `C₂'`, whose
interface the residual interface `J'` contains, is one against `J'`. The calls of `C₂`, callbacks
included, pass through the link as calls of `C₂'`. -/
theorem pwp_link_residual_shift [J'.Composable] [Persistent R] (hST : NSet.Disjoint S T)
    (h₁ : C₁.Impl S d (C₁ ∪ C₂).iface T R J') (hs : C₂.Shift C₂' S d (C₁ ∪ C₂).iface T R J')
    (h₂ : C₂'.iface ≤ J') (hE : NSet.Disjoint E T) :
    R ∗ pwp S d (C₁ ∪ C₂).iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  pwp_link_call_ctx hST (h₁.union (Impl.of_shift hs h₂)) hE

/-- `pwp_link_residual_shift` for a client interface written as the union of the two
interfaces. -/
theorem pwp_link_residual_shift_iface_union [J'.Composable] [Persistent R]
    (hST : NSet.Disjoint S T) (h₁ : C₁.Impl S d (C₁.iface ∪ C₂.iface) T R J')
    (hs : C₂.Shift C₂' S d (C₁.iface ∪ C₂.iface) T R J') (h₂ : C₂'.iface ≤ J')
    (hE : NSet.Disjoint E T) :
    R ∗ pwp S d (C₁.iface ∪ C₂.iface) ⊥ E e Φ ⊢
      pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  (sep_mono_right pwp_iface_union.2).trans <| pwp_link_residual_shift hST
    (h₁.congr_client union_iface_le iface_union_le)
    (hs.congr_client union_iface_le iface_union_le) h₂ hE

/-- A call specification with one callback at a fixed mask, for the check that `Shift` holds of
a specification with a callback: the call `c` hands over the callback `f`, a weakest
precondition at the mask `M` with the postcondition `True`, and returns `v`. -/
private def handOver (c : Expr) (hc : toVal c = none) (M : NSet Nm) (f : Expr) (v : Val) :
    CallSpec PROP Nm Expr Val where
  spec W _ e Q := iprop(⌜e = c⌝ ∗ W (M, f, fun _ => iprop(True)) ∗ Q v)
  mono _ _ h _ _ _ := sep_mono_right (sep_mono_left (h _))
  wand _ _ _ _ _ := by
    iintro ⟨⟨%he, HW, HQ⟩, H⟩
    isplitr
    · ipureintro; exact he
    isplitl [HW]
    · iexact HW
    · iapply H
      iexact HQ
  not_value _ _ _ _ := by
    iintro ⟨%he, -⟩
    ipureintro
    exact he ▸ hc
  mask_mono _ _ _ _ _ _ := .rfl

omit [BIAffine PROP] in
/-- A specification with a callback at the mask `M` shifts, for names `T` disjoint from `M`, to
the specification with the callback at the mask `M ∪ T`: the handles and the callback make up
the linked family at `M ∪ T`. So the handles implement it against the interface of the shifted
specification. -/
example {c : Expr} (hc : toVal c = none) {M : NSet Nm} {f : Expr} {v : Val}
    (hM : NSet.Disjoint M T) :
    (handOver c hc M f v).Shift (handOver c hc (NSet.union M T) f v) S d J T R J' ∧
      (handOver c hc M f v).Impl S d J T R (handOver c hc (NSet.union M T) f v).iface := by
  have hs : ∀ J', (handOver c hc M f v).Shift (handOver c hc (NSet.union M T) f v)
      S d J T R J' := by
    intro J' E e Q _
    dsimp only [handOver]
    iintro ⟨HR, %he, H, HQ⟩
    isplitr
    · ipureintro; exact he
    isplitl [HR H]
    · ileft
      iapply linked_linkedCtx
      iapply linked_intro hM
      isplitl [HR]
      · iexact HR
      · iexact H
    · iexact HQ
  exact ⟨hs J', Impl.of_shift (hs _) (Iface.le_refl _)⟩

end CallSpec

end NoStepIndex
