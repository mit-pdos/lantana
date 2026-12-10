import NoStepIndex.Program.WeakestPre
import NoStepIndex.Inv.WorldOrder

/-! # Composition of weakest preconditions

Besides the mask, the weakest precondition `pwp S d J X E e Φ`
(`NoStepIndex/Program/WeakestPre.lean`) has three parameters that describe the context of the
program: the domain `S` of the invariant names that it may use and the decoder `d` that reads
their labels (together, the *world*), and the interface `J` of the operations that it uses
without implementing them. This file gives the composition rules for the three parameters.
The monotonicity rules hold against every interface; linking (`pwp_link`) asks the client
interface to be monotone in the mask (`Iface.MaskMono`), and linking a call specification, whose
obligation does not mention the client's evaluation context (`CallSpec.pwp_link_call`), asks the
residual interface to be composable.

## The orders

* *Interfaces* form a lattice: `J ≤ J'` when every operation of `J` is one of `J'`, for every
  family of continuations (`Iface.le_refl`, `Iface.le_trans`); the least interface is the empty
  interface `∅` (`Iface.empty_le`) and the join is the union `∪` (`Iface.le_union_left`,
  `Iface.le_union_right`, `Iface.union_le`). The interface of every call specification is
  composable (`Iface.Composable`, `CallSpec.composable_iface`), so are `∅` and the union of two
  composable interfaces (`Iface.composable_empty`, `Iface.composable_union`), and other
  interfaces can be (the context store of the kernel, `Examples/Kernel/Store.lean`). A composable
  interface is monotone in the mask (`Iface.MaskMono`), and so are `∅` and the union of two
  interfaces monotone in the mask (`Iface.maskMono_empty`, `Iface.maskMono_union`). That an
  interface is contained in a tree of unions is found by instance search (`Iface.Sub`).
* *Worlds* are ordered by extension (`SubWorld`, `NoStepIndex/Inv/WorldOrder.lean`): the domain
  grows and every masked update of the smaller world is one of the larger. Decoders that agree
  on the labels admitted by the names of the domain (`DecAgree`) extend each other.
* *Masks* are ordered by inclusion.

## The one monotonicity theorem

Against every interface, a specification proved in a world, against an interface, at a mask
and at a coinduction hypothesis, is one in every larger world, against every larger interface, at every larger mask and at every hypothesis that contains the first at every larger
mask (`pwp_weaken_hyp`, the joint monotonicity `pwp_mono_world` for extensions of worlds); from
the empty hypothesis, at every hypothesis (`pwp_weaken`). Its forms: with containment found by
instance search (`pwp_sub`) and with a postcondition weakened by a wand (`pwp_weaken_wand`).
Between decoders that agree on the labels admitted by the names of the domain the weakest
precondition is the same, against every interface and at every hypothesis
(`pwp_congr_dec_hyp`, by a coinduction that changes the decoder alone; `pwp_congr_dec` at the
empty hypothesis).
The interface alone grows in the same world, at every hypothesis (`pwp_sub_iface`).

## Call specifications

Call specifications (`CallSpec`) have an empty specification and unions (`spec₁ ∨ spec₂`); the
interface of the empty specification is the empty interface and the interface of a union is the
union of the interfaces (`CallSpec.iface_empty`, `CallSpec.iface_union`, so `pwp_iface_empty`,
`pwp_iface_union`). A call specification is *first order* (`CallSpec.FirstOrder`) when it does
not read the family of weakest preconditions: it takes no callback. It *frames persistent
propositions* (`CallSpec.PersFrame`) when a persistent proposition may be framed into that
family; then so does its interface (`CallSpec.persFrame_iface`, `Iface.PersFrame`). The empty
specification, unions, first-order specifications and families over tokens frame persistent
propositions. A call of `C` is an operation of every interface that contains `C.iface`
(`CallSpec.pwp_call_le`, `CallSpec.pwp_call_sub`).

## Calling a library by interface or by handle

`C.Callable S d J T R` is the rule of a call of `C` (`CallSpec.gwp_call`: the callbacks at the
guarded hypothesis usable at once, at all hypotheses) over `S` against `J`, from a persistent
handle `R`, at the masks that contain the names `T`. An interface that contains `C.iface` gives it
with any names and handle (`CallSpec.Callable.of_le`, `CallSpec.Callable.of_sub`); so does the
handle of a library whose calls are closed programs (`CallSpec.Callable.of_closed`). It is
monotone in the names and the handle and closed under unions (`CallSpec.Callable.mono`,
`CallSpec.Callable.union`). The operations of a library built on another are proved once from
`Callable`: through the lower library's interface, which is linked later, or from its handle,
and then the two are one library, linked in one step.

## Families over tokens

An interface that mentions a run-time handle (the interface of the one queue `q`) is replaced by
a *static* one. For a family `C : H → CallSpec` of per-instance call specifications over
first-order instance data `H`, and a token `tok : H → PROP` ("`h` is a registered instance"),
`CallSpec.family tok C` is the call specification "a call of `C h`, for some `h` whose token is
given" (`CallSpec.family_spec`, `CallSpec.family_intro`). A client calls the instance `h` given
its token (`CallSpec.pwp_call_family_le`, `CallSpec.pwp_call_family_sub`), a family of
first-order specifications is first order (`CallSpec.firstOrder_family`), and the shifts of the
instances give a shift of the family (`CallSpec.Shift.family`). Per-instance
implementations, with persistent per-instance handles, implement the family, given a lookup that
turns the family's handles and a token into the instance's handle under a masked update
(`CallSpec.Implements.family`). Nothing depends on how tokens are built: `tok` and the lookup are
hypotheses; two checks without ghost state close the file.

The same for interfaces that are not call specifications: `Iface.family tok J` is the interface
"an operation of `J h`, for some `h` whose token is given"; for call specifications it agrees with
the interface of the family (`CallSpec.iface_family`). It is monotone in the mask, composable or
frames persistent propositions when every instance is or does (`Iface.maskMono_family`,
`Iface.composable_family`, `Iface.persFrame_family`), and
it is linked by `pwp_link_family`, the analogue of `CallSpec.Implements.family` directly on top of
`pwp_link`.

**From an instance to its family.** Client lemmas are stated against every interface that
contains the per-instance interface (`[Iface.Sub (queueIface r q) J]`). They carry over to the
static interface unchanged: given the persistent token `tok h`, a weakest precondition against
`J h ∪ J'` is one against `J'` when `J'` contains the family (`pwp_of_instance`; for call
specifications `CallSpec.pwp_of_instance`, with the containment found by instance search). The
containment holds only in the presence of the token, which is carried along the coinduction and
into every callback (`gwp_mono_iface_pers`, `NoStepIndex/Program/WeakestPre.lean`), so the
instance's interface and `J'` must frame persistent propositions. The bridge iterates, one token
per instance.

## The algebra of implementations

`C.Impl S d J T R J'` says that the persistent handles `R` of the invariants named in `T`
implement the calls of `C` that clients over `S` against `J` make: each call at a mask `E` that
contains `T` runs over `S ∪ T` at the same mask, against the residual interface `J'`, with the
linked family (`linked`) as its coinduction hypothesis (the obligation of
`CallSpec.pwp_link_call`). An implementation may run client code, a callback it was given or one
it took out of an invariant, in tail position or under an evaluation context of its own, and
continue afterwards. `C.Implements S d J T₀ R₀ J'` says the same in every larger linking
context: for every set of names `T ⊇ T₀` and all persistent handles `R` that give `R₀`. No
condition relates the client's domain `S` and the names `T`. Implementations compose:

* the implementations of a union are the unions of implementations (`Implements.union`), with
  the union of the names and the conjunction of the handles; implementations of two
  specifications with the same names and the same handles are one of their union, with those
  names and handles (`Implements.union_shared`);
* a first-order specification passes through a link untouched (`Implements.pass`): its calls are
  issued again against the residual interface, at the same mask;
* a specification with callbacks passes through a link as its *shift* (`CallSpec.Shift`): the
  calls of `C` by clients over `S` are calls of a specification `C'` in the linked world, at the
  same mask, with the callbacks in the linked family; `R` implements `C` by issuing the calls of
  `C'` again, against a residual interface that contains `C'.iface` (`Impl.of_shift`). A
  first-order specification shifts to itself (`Shift.of_firstOrder`), the shifts of two
  specifications give a shift of their union (`Shift.union`), the shifts of the instances of a
  family over tokens give a shift of the family (`Shift.family`), and in one linking context the
  implementations of a union are the unions of implementations (`Impl.union`);
* the empty specification has every implementation (`Implements.empty`), implementations are
  monotone in the names, the handles and the residual interface (`Implements.mono`), and they
  only depend on the client interface up to equivalence (`Implements.congr_client`, and in one
  linking context `Impl.congr_client`, `Shift.congr_client`); the linked family is monotone in
  the client interface and in the handles (`linked_mono_iface`, `linked_mono_handle`);
* closed programs that implement the calls over `S ∪ T₀` at every mask that contains `T₀` are an
  implementation in every larger linking context, against every residual interface
  (`Implements.of_closed`);
* per-instance implementations with the same names implement a family over tokens, with handles
  `R₀` from which the handle of each registered instance is looked up (`Implements.family`): a
  call of the instance `h` looks its handle up, runs the instance's implementation with the
  handles `R ∗ Rh h`, and returns to the linked family of `R` (`linked_mono_handle`);
* a handle that is an existential implements what each of its witnesses implements, and a
  handle with a pure fact what the rest implements under that fact (`Implements.exists_handle`,
  `Implements.pure_handle`): an implementation is proved for the components of a value
  (`(#l, #c)`) and holds for the handle `∃ l c, ⌜q = (#l, #c)⌝ ∗ …` of the value.

Linking an implementation is `CallSpec.pwp_link_implements`, through `CallSpec.pwp_link_call`:
a client over `S` at any mask `E` gives a program over `S ∪ T` at the mask `E ∪ T`, with no
hypothesis on `S`, `E` and `T` (at a mask `E` that contains `T`, a program at the mask `E`:
`CallSpec.pwp_link_implements_of_subset`). When the names `T` are already in the client's domain
the linked program is in the client's own world (`CallSpec.pwp_link_implements_same_world`). With
the algebra linking gives partial linking, in which a first-order part of the interface remains
(`CallSpec.pwp_link_residual`) or a part with callbacks remains shifted
(`CallSpec.pwp_link_residual_shift`), and the simultaneous linking of two implementations whose
callbacks may use both (`CallSpec.pwp_link_union`); all also for a client interface written as
the union of the two interfaces (`CallSpec.pwp_link_residual_iface_union`,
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

/-! ### Families of interfaces over tokens -/

section family

variable {H : Type _} {tok : H → PROP} {W : NSet Nm × Expr × (Val → PROP) → PROP}
  {a : NSet Nm × Expr × (Val → PROP)}

/-- The interface of a family of interfaces over tokens: an operation of `J h` for some instance
`h` whose token `tok h` is given. For a family of call specifications it is the interface of the
family of the specifications (`CallSpec.iface_family_le`, `CallSpec.family_iface_le`). -/
def family (tok : H → PROP) (J : H → Iface PROP Nm Expr Val) : Iface PROP Nm Expr Val where
  op W a := iprop(∃ h, tok h ∗ (J h) W a)
  mono _ _ hW a := exists_mono fun h => sep_mono_right ((J h).mono hW a)

/-- An operation of the family is an operation of some instance whose token is given. -/
theorem family_apply {J : H → Iface PROP Nm Expr Val} :
    family tok J W a = iprop(∃ h, tok h ∗ (J h) W a) :=
  rfl

/-- An operation of the instance `h`, with its token, is an operation of the family. -/
theorem family_intro {J : H → Iface PROP Nm Expr Val} {h : H} :
    tok h ∗ (J h) W a ⊢ family tok J W a :=
  exists_intro (Ψ := fun h => iprop(tok h ∗ (J h) W a)) h

/-- The interface of a family is contained in an interface that contains every instance under its
token. -/
theorem family_le {J : H → Iface PROP Nm Expr Val} (h : ∀ h W a, tok h ∗ (J h) W a ⊢ J' W a) :
    family tok J ≤ J' :=
  fun W a => exists_elim fun h' => h h' W a

/-- The interface of a family of interfaces that frame persistent propositions frames them: the
proposition passes the token and enters the instance. -/
instance persFrame_family {J : H → Iface PROP Nm Expr Val} [hJ : ∀ h, (J h).PersFrame] :
    (family tok J).PersFrame :=
  ⟨fun P _ W a => sep_exists_left.1.trans <| exists_mono fun h =>
    sep_left_comm.1.trans (sep_mono_right ((hJ h).pers_frame P W a))⟩

end family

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

/-- A call specification *frames persistent propositions* when a persistent proposition may be
framed into the family of weakest preconditions that it mentions. The postcondition needs no
clause: `C.wand` weakens it, with a copy of the proposition. Then the interface of the
specification frames persistent propositions (`persFrame_iface`, `Iface.PersFrame`). The empty
specification, unions, first-order specifications and families over tokens frame them. -/
class PersFrame (C : CallSpec PROP Nm Expr Val) : Prop where
  /-- A persistent proposition is framed into the weakest preconditions of a call. -/
  pers_frame : ∀ (P : PROP) [Persistent P] (W : NSet Nm × Expr × (Val → PROP) → PROP) E e Q,
    P ∗ C.spec W E e Q ⊢ C.spec (fun a => iprop(P ∗ W a)) E e Q

/-- The empty call specification frames persistent propositions. -/
instance persFrame_empty : (∅ : CallSpec PROP Nm Expr Val).PersFrame :=
  ⟨fun _ _ _ _ _ _ => sep_false.1⟩

/-- The union of two call specifications that frame persistent propositions frames them. -/
instance persFrame_union [h₁ : C₁.PersFrame] [h₂ : C₂.PersFrame] : (C₁ ∪ C₂).PersFrame :=
  ⟨fun P _ W E e Q =>
    sep_or_left.1.trans (or_mono (h₁.pers_frame P W E e Q) (h₂.pers_frame P W E e Q))⟩

/-- A first-order call specification frames persistent propositions (in an affine logic): it
does not read the family, so the proposition is dropped. -/
instance (priority := low) persFrame_of_firstOrder [BIAffine PROP] [h : C.FirstOrder] :
    C.PersFrame :=
  ⟨fun _ _ W E e Q => sep_elim_right.trans (h.indep W _ E e Q)⟩

/-- The interface of a call specification that frames persistent propositions frames them: the
proposition is framed into the weakest preconditions of the call by `PersFrame.pers_frame`, and a
copy of it into the continuation of the caller, in the postcondition, by `C.wand`. -/
instance persFrame_iface [hC : C.PersFrame] : C.iface.PersFrame :=
  ⟨fun P _ W a => sep_exists_left.1.trans <| exists_mono fun _ => sep_exists_left.1.trans <|
    exists_mono fun e => sep_left_comm.1.trans <| sep_mono_right <|
      (sep_mono_left persistent_sep_dup_mp).trans <| sep_assoc.1.trans <|
        (sep_mono_right (hC.pers_frame P W a.1 e _)).trans <| sep_comm.1.trans <|
          (sep_mono_right (forall_intro fun _ => wand_intro .rfl)).trans (C.wand _ _ _ _ _)⟩

/-- Instance search through the interfaces of unions of call specifications, in both
positions, and through unions of interfaces. -/
example {C₃ : CallSpec PROP Nm Expr Val} :
    Iface.Sub C₂.iface (C₁ ∪ (C₂ ∪ C₃)).iface ∧
      Iface.Sub (C₁ ∪ C₃).iface (C₁.iface ∪ (C₂.iface ∪ C₃.iface)) ∧
      Iface.Sub (C₃ ∪ C₁).iface ((C₁ ∪ C₂) ∪ C₃).iface ∧
      Iface.Sub (C₁.iface ∪ C₂.iface) (C₁ ∪ C₂).iface :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-! ### Families over tokens -/

section family

variable {H : Type _} {tok : H → PROP}

/-- The call specification of a family over tokens: a call of `C h` for some instance `h` whose
token `tok h` is given. The instances `h : H` are first-order data (no run-time handle occurs in
the specification); the token says that `h` is a registered instance. -/
def family (tok : H → PROP) (C : H → CallSpec PROP Nm Expr Val) : CallSpec PROP Nm Expr Val where
  spec W E e Q := iprop(∃ h, tok h ∗ (C h).spec W E e Q)
  mono _ _ hW E e Q := exists_mono fun h => sep_mono_right ((C h).mono hW E e Q)
  wand W E e Q Q' := sep_exists_right.1.trans <| exists_mono fun h =>
    sep_assoc.1.trans (sep_mono_right ((C h).wand W E e Q Q'))
  not_value W E e Q := exists_elim fun h =>
    (sep_mono_right ((C h).not_value W E e Q)).trans sep_elim_right
  mask_mono W E E' e Q hE := exists_mono fun h => sep_mono_right ((C h).mask_mono W E E' e Q hE)

/-- A call of the family satisfies the call specification of some instance whose token is
given. -/
theorem family_spec {C : H → CallSpec PROP Nm Expr Val} :
    (family tok C).spec W E e Q = iprop(∃ h, tok h ∗ (C h).spec W E e Q) :=
  rfl

/-- A call of the instance `h`, with its token, is a call of the family. -/
theorem family_intro {C : H → CallSpec PROP Nm Expr Val} {h : H} :
    tok h ∗ (C h).spec W E e Q ⊢ (family tok C).spec W E e Q :=
  exists_intro (Ψ := fun h => iprop(tok h ∗ (C h).spec W E e Q)) h

/-- A family of first-order call specifications is first order. -/
instance firstOrder_family {C : H → CallSpec PROP Nm Expr Val} [hC : ∀ h, (C h).FirstOrder] :
    (family tok C).FirstOrder :=
  ⟨fun W W' E e Q => exists_mono fun h => sep_mono_right ((hC h).indep W W' E e Q)⟩

/-- A family of call specifications that frame persistent propositions frames them: the
proposition passes the token and enters the instance. -/
instance persFrame_family {C : H → CallSpec PROP Nm Expr Val} [hC : ∀ h, (C h).PersFrame] :
    (family tok C).PersFrame :=
  ⟨fun P _ W E e Q => sep_exists_left.1.trans <| exists_mono fun h =>
    sep_left_comm.1.trans (sep_mono_right ((hC h).pers_frame P W E e Q))⟩

/-- The interface of a family of call specifications and the family of their interfaces agree,
up to moving the existential over the instance past the evaluation context of the call. -/
theorem iface_family {C : H → CallSpec PROP Nm Expr Val} {a : NSet Nm × Expr × (Val → PROP)} :
    (family tok C).iface W a ⊣⊢ Iface.family tok (fun h => (C h).iface) W a := by
  constructor
  · refine exists_elim fun ctx => exists_elim fun e => ?_
    refine sep_exists_left.1.trans (exists_mono fun h => ?_)
    refine sep_left_comm.1.trans (sep_mono_right ?_)
    exact (exists_intro (Ψ := fun e' => iprop(⌜Context ctx ∧ a.2.1 = ctx e'⌝ ∗
      (C h).spec W a.1 e' (fun v => W (a.1, ctx (ofVal v), a.2.2)))) e).trans
      (exists_intro (Ψ := fun ctx => iprop(∃ e', ⌜Context ctx ∧ a.2.1 = ctx e'⌝ ∗
        (C h).spec W a.1 e' (fun v => W (a.1, ctx (ofVal v), a.2.2)))) ctx)
  · refine exists_elim fun h => ?_
    refine sep_exists_left.1.trans (exists_mono fun ctx => ?_)
    refine sep_exists_left.1.trans (exists_mono fun e => ?_)
    exact sep_left_comm.1.trans (sep_mono_right (family_intro (tok := tok) (C := C)))

/-- The interface of a family of call specifications is below the family of their
interfaces. -/
theorem iface_family_le {C : H → CallSpec PROP Nm Expr Val} :
    (family tok C).iface ≤ Iface.family tok (fun h => (C h).iface) :=
  fun _ _ => iface_family.1

/-- The family of the interfaces of call specifications is below the interface of their
family. -/
theorem family_iface_le {C : H → CallSpec PROP Nm Expr Val} :
    Iface.family tok (fun h => (C h).iface) ≤ (family tok C).iface :=
  fun _ _ => iface_family.2

end family

end algebra

end CallSpec

section ifaceFamily

variable {PROP : Type _} [BI PROP] {Nm Expr State Obs Val : Type _}
  [Language Expr State Obs Val] {H : Type _} {tok : H → PROP}

/-- The interface of a family of interfaces over tokens that are monotone in the mask is
monotone in the mask. -/
instance Iface.maskMono_family {J : H → Iface PROP Nm Expr Val} [hJ : ∀ h, (J h).MaskMono] :
    (Iface.family tok J).MaskMono :=
  ⟨fun W hW E E' e Φ hE =>
    exists_mono fun h => sep_mono_right ((hJ h).mask_mono W hW E E' e Φ hE)⟩

/-- The interface of a family of composable interfaces over tokens is composable: the token is
carried along, and the instance is composable. -/
instance Iface.composable_family {J : H → Iface PROP Nm Expr Val} [hJ : ∀ h, (J h).Composable] :
    (Iface.family tok J).Composable where
  toMaskMono := Iface.maskMono_family
  not_value W E v Φ := exists_elim fun h =>
    (sep_mono_right ((hJ h).not_value W E v Φ)).trans sep_false.1
  ctx_frame ctx _ F W E e Ψ Φ := sep_exists_right.1.trans <| exists_mono fun h =>
    sep_assoc.1.trans (sep_mono_right ((hJ h).ctx_frame ctx F W E e Ψ Φ))

end ifaceFamily

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

/-! ## Monotonicity in the world, the interface and the mask -/

section world

variable {S S' : NSet Nm} {d d' : K → PROP} {J J' : Iface PROP Nm Expr Val}
  {X : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr} {Φ Ψ : Val → PROP}

/-- A specification proved in a world is one in every larger world: a weakest precondition at
the empty hypothesis is one in every extension of the world, against every larger interface, at
every larger mask and at every hypothesis. -/
theorem pwp_weaken (hw : SubWorld S d S' d') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ⊢ pwp S' d' J' X E' e Φ :=
  pwp_mono_world hw.subset hw.fupd_le hJ (fun _ => false_elim) hE

/-- `pwp_weaken` with the postcondition weakened by a wand. -/
theorem pwp_weaken_wand (hw : SubWorld S d S' d') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp S' d' J' X E' e Ψ :=
  pwp_wand.trans (pwp_weaken hw hJ hE)

/-- `pwp_weaken` for an interface contained in the other, found by instance search. -/
theorem pwp_sub [Iface.Sub J J'] (hw : SubWorld S d S' d') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ⊢ pwp S' d' J' X E' e Φ :=
  pwp_weaken hw Iface.Sub.le hE

omit [BIAffine PROP] in
/-- Weakening of the interface alone, to an interface that contains it, found by instance
search: in the same world, at the same mask and at every hypothesis (`gwp_mono_iface`). -/
theorem pwp_sub_iface [Iface.Sub J J'] : pwp S d J X E e Φ ⊢ pwp S d J' X E e Φ :=
  gwp_mono_iface Iface.Sub.le

/-- `pwp_weaken` at any hypothesis: a weakest precondition with the hypothesis `X` is one in
every extension of the world, against every larger interface, at every larger mask, with every
hypothesis `X'` that contains `X` (at every larger mask; `pwp_mono_world` needs it only at the
same mask). -/
theorem pwp_weaken_hyp {X' : NSet Nm × Expr × (Val → PROP) → PROP} (hw : SubWorld S d S' d')
    (hJ : J ≤ J') (hX : ∀ E E' e Φ, NSet.Subset E E' → X (E, e, Φ) ⊢ X' (E', e, Φ))
    (hE : NSet.Subset E E') : pwp S d J X E e Φ ⊢ pwp S' d' J' X' E' e Φ :=
  pwp_mono_world hw.subset hw.fupd_le hJ (fun ⟨E, e, Φ⟩ => hX E E e Φ (NSet.Subset.refl E)) hE

/-- The weakest precondition over `S` depends on the decoder only at the labels admitted by the
names of `S`, against every interface and at every hypothesis: the decoder occurs only in the
masked updates over `S`, which decoders that agree there make equivalent. -/
theorem pwp_congr_dec_hyp (h : DecAgree S d d') : pwp S d J X E e Φ ⊣⊢ pwp S d' J X E e Φ :=
  ⟨pwp_mono_world (NSet.Subset.refl S) (SubWorld.of_decAgree h).fupd_le (Iface.le_refl J)
      (fun _ => .rfl) (NSet.Subset.refl E),
    pwp_mono_world (NSet.Subset.refl S) (SubWorld.of_decAgree h.symm).fupd_le (Iface.le_refl J)
      (fun _ => .rfl) (NSet.Subset.refl E)⟩

/-- `pwp_congr_dec_hyp` at the empty hypothesis. -/
theorem pwp_congr_dec (h : DecAgree S d d') : pwp S d J ⊥ E e Φ ⊣⊢ pwp S d' J ⊥ E e Φ :=
  pwp_congr_dec_hyp h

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
  ⟨gwp_mono_iface iface_empty_le, gwp_of_empty⟩

omit [BIAffine PROP] in
/-- The interface of a union of call specifications and the union of their interfaces give the
same weakest precondition. -/
theorem pwp_iface_union :
    pwp S d (C₁ ∪ C₂).iface X E e Φ ⊣⊢ pwp S d (C₁.iface ∪ C₂.iface) X E e Φ :=
  ⟨gwp_mono_iface iface_union_le, gwp_mono_iface union_iface_le⟩

omit [BIAffine PROP] in
/-- The rule of a call against an interface that contains the interface of the call
specification: a call that satisfies the specification with the postcondition `Φ` satisfies
`pwp`; the weakest preconditions that the specification mentions may be the coinduction
hypothesis. -/
theorem pwp_call_le (h : C.iface ≤ J) :
    C.spec (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) E e Φ ⊢ pwp S d J X E e Φ :=
  (C.mono_post fun _ => gwp_value.trans or_intro_r).trans <|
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

section family

variable {H : Type _} {tok : H → PROP} {h : H}

omit [BIAffine PROP] in
/-- The rule of a call of an instance of a family, against an interface that contains the
interface of the family: a call that satisfies the call specification of the instance `h` with
the postcondition `Φ`, given the token of `h`, satisfies `pwp`. -/
theorem pwp_call_family_le {C : H → CallSpec PROP Nm Expr Val} (hJ : (family tok C).iface ≤ J) :
    tok h ∗ (C h).spec (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) E e Φ ⊢
      pwp S d J X E e Φ :=
  family_intro.trans (pwp_call_le hJ)

omit [BIAffine PROP] in
/-- `pwp_call_family_le` with the containment found by instance search. -/
theorem pwp_call_family_sub {C : H → CallSpec PROP Nm Expr Val}
    [Iface.Sub (family tok C).iface J] :
    tok h ∗ (C h).spec (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) E e Φ ⊢
      pwp S d J X E e Φ :=
  pwp_call_family_le Iface.Sub.le

end family

end CallSpec

/-! ## Operations callable by interface or by handle

A proof of code that calls the operations of `C` needs one rule, the rule of a call: a call that
satisfies `C.spec`, with its callbacks at the guarded hypothesis usable at once, satisfies `gwp`
at all hypotheses (`CallSpec.gwp_call`). `C.Callable S d J T R` is that rule over `S` against
`J`, from a persistent handle `R`, at the masks that contain the names `T`. There are two ways to
have it:

* *by interface*: the operations of `C` are operations of `J` (`Callable.of_le`,
  `Callable.of_sub`), with any names and any handle;
* *by handle*: every call is a closed program from `R` at the masks that contain `T`
  (`Callable.of_closed`, `Lock.lock_callable` of `Examples/Lock.lean`), or the library has its
  own rule of a call from `R`: a higher-order operation runs its callback at the guarded
  hypothesis (`WithLock.withLock_callable` of `Examples/WithLock.lean`, from
  `WithLock.withLock_spec`).

A library whose operation proofs take `Callable` for the operations of another library is proved
once for both: against an interface that contains the lower library's, and linked with it later,
or from the lower library's handle, and then the two are one library with one link (the task
queue on the lock, `Examples/TaskQueue.lean`). -/

namespace CallSpec

variable {S : NSet Nm} {d : K → PROP} {C C₁ C₂ : CallSpec PROP Nm Expr Val}
  {J : Iface PROP Nm Expr Val} {T T' : NSet Nm} {R R' : PROP}

omit [BIAffine PROP] in
/-- The operations of `C` are callable over `S` at the decoder `d` against `J`, from `R`, at the
masks that contain `T`: at all hypotheses `r` and `g`, a call that satisfies `C.spec`, with the
weakest preconditions it mentions at the guarded hypothesis usable at once, satisfies `gwp`. It is
the rule of a call (`CallSpec.gwp_call`), with a handle and names. -/
def Callable (C : CallSpec PROP Nm Expr Val) (S : NSet Nm) (d : K → PROP)
    (J : Iface PROP Nm Expr Val) (T : NSet Nm) (R : PROP) : Prop :=
  ∀ (r g : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP),
    NSet.Subset T E →
      R ∗ C.spec (fun a => gwp S d J g g a.1 a.2.1 a.2.2) E e Φ ⊢ gwp S d J r g E e Φ

/-- **By interface.** The operations of `C` are callable against every interface that contains
`C.iface`, with any names and any handle: the call is an operation of the interface
(`iface_gwp`). -/
theorem Callable.of_le (h : C.iface ≤ J) : C.Callable S d J T R :=
  fun _ _ _ _ _ _ => sep_elim_right.trans <| (C.mono_post fun _ => gwp_value).trans <|
    iface_intro.trans <| (h _ _).trans iface_gwp

/-- `Callable.of_le` with the containment found by instance search. -/
theorem Callable.of_sub [Iface.Sub C.iface J] : C.Callable S d J T R :=
  Callable.of_le Iface.Sub.le

omit [BIAffine PROP] in
/-- **By handle.** A closed call lemma (from `R`, every call at a mask that contains `T`, whatever
its callbacks, is a weakest precondition against the empty interface at the empty hypothesis)
makes the operations of `C` callable against every interface. -/
theorem Callable.of_closed
    (h : ∀ W E e Q, NSet.Subset T E → R ∗ C.spec W E e Q ⊢ pwp S d ∅ ⊥ E e Q) :
    C.Callable S d J T R :=
  fun _ _ _ _ _ hE => (h _ _ _ _ hE).trans <|
    (gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim).trans gwp_of_empty

omit [BIAffine PROP] in
/-- Callability is monotone in the names and the handle. -/
theorem Callable.mono (h : C.Callable S d J T R) (hT : NSet.Subset T T') (hR : R' ⊢ R) :
    C.Callable S d J T' R' :=
  fun r g E e Φ hE => (sep_mono_left hR).trans (h r g E e Φ (hT.trans hE))

omit [BIAffine PROP] in
/-- The operations of a union are callable when those of both parts are, with the same names and
handle. -/
theorem Callable.union (h₁ : C₁.Callable S d J T R) (h₂ : C₂.Callable S d J T R) :
    (C₁ ∪ C₂).Callable S d J T R :=
  fun r g E e Φ hE => sep_or_left.1.trans (or_elim (h₁ r g E e Φ hE) (h₂ r g E e Φ hE))

end CallSpec

/-! ## Instances of families over tokens

A client lemma stated against every interface that contains the interface `J h` of one instance
(the interface of the one queue `q`) applies to a static interface `J'` that contains the family
`Iface.family tok J`, given the persistent token `tok h`: under the token, the instance's
interface is contained in the family (`pwp_of_instance`, and `CallSpec.pwp_of_instance` for
call specifications, with the containment found by instance search). The token is carried along
the coinduction by `gwp_mono_iface_pers`, which needs `J h` and `J'` to frame persistent
propositions (`Iface.PersFrame`). The bridge iterates, one token per instance.

A family of general interfaces, which need not be call specifications (the context store of
`Examples/Kernel/Store.lean`, whose switch is an instruction with an opaque continuation), is
linked by `pwp_link_family`, the analogue of `CallSpec.Implements.family` on top of `pwp_link`:
the handle of the instance called is looked up under a masked update, the instance's obligation
is applied with it, and the continuations return to the linked family of the shared handles
(`linked_mono_handle`). -/

section familyInstance

variable {S : NSet Nm} {d : K → PROP} {J' : Iface PROP Nm Expr Val}
  {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}
  {H : Type _} {tok : H → PROP} {h : H}

/-- **The bridge from an instance to its family.** Given the persistent token of the instance
`h`, a weakest precondition against the interface `J h` of the instance joined with an interface
`J'` that contains the interface of the family is one against `J'`, at the same hypothesis: an
operation of `J h` is one of the family with the token (`Iface.family_intro`), and the token
enters the continuations of every step and every operation (`gwp_mono_iface_pers`). -/
theorem pwp_of_instance [Persistent (tok h)] {J : H → Iface PROP Nm Expr Val}
    [(J h).PersFrame] [J'.PersFrame] (hJ : Iface.family tok J ≤ J') :
    tok h ∗ pwp S d (J h ∪ J') X E e Φ ⊢ pwp S d J' X E e Φ := by
  refine gwp_mono_iface_pers fun W a =>
    sep_or_left.1.trans (or_elim ?_ (Iface.PersFrame.pers_frame _ W a))
  exact (sep_mono_left persistent_sep_dup_mp).trans <| sep_assoc.1.trans <|
    (sep_mono_right (Iface.PersFrame.pers_frame _ W a)).trans <|
      Iface.family_intro.trans (hJ _ _)

/-- **The bridge for a family of call specifications.** Given the persistent token of the instance
`h`, a weakest precondition against the interface of the call specification `C h` joined with an
interface `J'` that contains the interface of the family `CallSpec.family tok C` (found by
instance search) is one against `J'`. So a client lemma proved against every interface that
contains `(C h).iface` holds, unchanged, against the static interface. -/
theorem CallSpec.pwp_of_instance [Persistent (tok h)] {C : H → CallSpec PROP Nm Expr Val}
    [(C h).PersFrame] [J'.PersFrame] [Iface.Sub (CallSpec.family tok C).iface J'] :
    tok h ∗ pwp S d ((C h).iface ∪ J') X E e Φ ⊢ pwp S d J' X E e Φ :=
  NoStepIndex.pwp_of_instance (J := fun h => (C h).iface)
    (Iface.le_trans CallSpec.family_iface_le Iface.Sub.le)

/-- The bridge iterates: with the tokens of two instances `h₁` and `h₂`, a weakest precondition
against `(C h₁).iface ∪ ((C h₂).iface ∪ J')` is one against `J'`. The first step finds the
containment of the family in `(C h₂).iface ∪ J'` and its framing by instance search. -/
example [∀ h, Persistent (tok h)] {C : H → CallSpec PROP Nm Expr Val} [∀ h, (C h).PersFrame]
    [J'.PersFrame] [Iface.Sub (CallSpec.family tok C).iface J'] {h₁ h₂ : H} :
    tok h₁ ∗ tok h₂ ∗ pwp S d ((C h₁).iface ∪ ((C h₂).iface ∪ J')) X E e Φ ⊢
      pwp S d J' X E e Φ :=
  sep_left_comm.1.trans <| (sep_mono_right CallSpec.pwp_of_instance).trans
    CallSpec.pwp_of_instance

/-- **Linking a family of interfaces.** A weakest precondition against the family of the
interfaces `J h` over the tokens `tok` (monotone in the mask, as `pwp_link` asks), over `S`, with
the persistent handles `R₀` of the invariants named in `T`, at a mask `E` that contains `T`, is
one against any residual interface `J'` over `S ∪ T` at the same mask, if the handles `R₀` and
the token of an instance
give that instance's persistent handle `Rh h` under a masked update (`hlook`), and every
operation of `J h` at a mask that contains `T` is implemented with the handles `R₀ ∗ Rh h`
(`hlink`, the obligation of `pwp_link` for the one instance). The continuations of the
implementation of an instance, in the linked family of `R₀ ∗ Rh h`, return to the linked family
of `R₀` (`linked_mono_handle`). The interfaces need not be call specifications
(`CallSpec.Implements.family` is the form for call specifications). -/
theorem pwp_link_family {T : NSet Nm} {R₀ : PROP} {J : H → Iface PROP Nm Expr Val}
    {Rh : H → PROP} [(Iface.family tok J).MaskMono] [Persistent R₀]
    [∀ h, Persistent (Rh h)]
    (hlook : ∀ h E, NSet.Subset T E → R₀ ∗ tok h ⊢ fupd (NSet.union S T) d E E (Rh h))
    (hlink : ∀ h E e Φ, NSet.Subset T E →
      iprop(R₀ ∗ Rh h) ∗
          (J h) (fun a => pwp S d (Iface.family tok J) ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union S T) d J' (linked S d (Iface.family tok J) T iprop(R₀ ∗ Rh h)) E e Φ)
    (hE : NSet.Subset T E) :
    R₀ ∗ pwp S d (Iface.family tok J) ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ E e Φ := by
  refine pwp_link (fun E e Φ hE => ?_) hE
  rw [Iface.family_apply]
  iintro ⟨#HR, %h, Htok, H⟩
  ihave Hlook := hlook h E hE $$ [Htok]
  · isplitl []
    · iexact HR
    · iexact Htok
  iapply fupd_gwp
  imod Hlook with #HRh
  imodintro
  iapply pwp_mono_hyp fun _ =>
    linked_mono_handle (R := iprop(R₀ ∗ Rh h)) (R' := R₀) sep_elim_left
  iapply hlink h E e Φ hE
  isplitl []
  · isplitl []
    · iexact HR
    · iexact HRh
  · iexact H

end familyInstance

/-! ## Implementations -/

namespace CallSpec

/-- The handles `R` of the invariants named in `T` implement the calls of `C` made by clients
over `S` against `J`: each call at a mask `E` that contains `T` runs over `S ∪ T` at the mask
`E`, against `J'`, with the linked family as its coinduction hypothesis (the obligation of
`CallSpec.pwp_link_call`). The implementation may run client code (a callback) in tail position
or under an evaluation context of its own, with a continuation. -/
def Impl (C : CallSpec PROP Nm Expr Val) (S : NSet Nm) (d : K → PROP)
    (J : Iface PROP Nm Expr Val) (T : NSet Nm) (R : PROP) (J' : Iface PROP Nm Expr Val) :
    Prop :=
  ∀ E e Q, NSet.Subset T E →
    R ∗ C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      pwp (NSet.union S T) d J' (linked S d J T R) E e Q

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
/-- A first-order call specification passes through a link untouched: a call is issued again,
at the same mask, against the residual interface, which contains the interface of the
specification. -/
theorem Implements.pass [C.FirstOrder] (h : C.iface ≤ J') :
    C.Implements S d J NSet.empty iprop(emp) J' :=
  fun _ _ _ _ hR E e Q _ =>
    (sep_mono_left hR).trans <| emp_sep.1.trans <| (FirstOrder.indep _ _ E e Q).trans <|
      pwp_call_le h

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
    (h T R hp (hT.trans hT') (hR'.trans hR) E e Q hE).trans (gwp_mono_iface hJ)

omit [BIAffine PROP] in
/-- An implementation depends on the client interface only up to equivalence. -/
theorem Implements.congr_client (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ J₁)
    (h : C.Implements S d J₁ T₀ R₀ J') : C.Implements S d J₂ T₀ R₀ J' :=
  fun T R hp hT hR E e Q hE =>
    (sep_mono_right (C.mono (fun _ => gwp_mono_iface h₂) E e Q)).trans <|
      (h T R hp hT hR E e Q hE).trans (pwp_mono_hyp fun _ => linked_mono_iface h₁)

/-- An implementation by closed programs: if every call of `C` at a mask `E` that contains the
names `T₀`, with the handles `R₀`, is a closed weakest precondition over `S ∪ T₀` at the mask `E`
(against the empty interface, at the empty hypothesis), then `R₀` implements `C` with the names
`T₀`, against every residual interface. The closed weakest preconditions move to every larger
linking context by `pwp_weaken`; such an implementation continues into no callback. -/
theorem Implements.of_closed
    (h : ∀ E e Q, NSet.Subset T₀ E →
      R₀ ∗ C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        pwp (NSet.union S T₀) d ∅ ⊥ E e Q) :
    C.Implements S d J T₀ R₀ J' :=
  fun _ _ _ hT hR E e Q hE =>
    (sep_mono_left hR).trans <| (h E e Q (hT.trans hE)).trans <|
      pwp_weaken (.of_subset fun k hk => Or.imp id (hT k) hk) (Iface.empty_le J')
        (NSet.Subset.refl E)

/-- **The implementation of a family.** Per-instance implementations, with the names `T₀` and
the persistent handles `Rh h`, implement the family over the tokens `tok` with the names `T₀`
and the handles `R₀`, if the handles `R₀` and the token of an instance give that instance's
handle (`hlook`), under a masked update over the linked domain `S ∪ T` at the mask `E` of the
call, for all names `T ⊇ T₀` and masks `E ⊇ T`. The intended `R₀` is an invariant named in `T₀`
that holds the handles of all registered instances; the lookup opens it, copies the persistent
handle out and closes it. A call of the instance `h` looks the handle up and runs the
implementation of `h` with the handles `R ∗ Rh h`; its continuations, in the linked family of
those handles, are in the linked family of `R` (`linked_mono_handle`). Instances with names of
their own are first given common names `T₀` that contain them all (`Implements.mono`). -/
theorem Implements.family {H : Type _} {tok : H → PROP} {C : H → CallSpec PROP Nm Expr Val}
    {Rh : H → PROP} [∀ h, Persistent (Rh h)]
    (himpl : ∀ h, (C h).Implements S d J T₀ (Rh h) J')
    (hlook : ∀ h T E, NSet.Subset T₀ T → NSet.Subset T E →
      R₀ ∗ tok h ⊢ fupd (NSet.union S T) d E E (Rh h)) :
    (CallSpec.family tok C).Implements S d J T₀ R₀ J' := by
  intro T R hR hT hRR E e Q hE
  haveI := hR
  rw [family_spec]
  iintro ⟨#HR, %h, Htok, H⟩
  ihave HR₀ := hRR $$ HR
  ihave Hlook := hlook h T E hT hE $$ [HR₀ Htok]
  · isplitl [HR₀]
    · iexact HR₀
    · iexact Htok
  iapply fupd_gwp
  imod Hlook with #HRh
  imodintro
  iapply pwp_mono_hyp fun _ => linked_mono_handle (R := iprop(R ∗ Rh h)) (R' := R) sep_elim_left
  iapply himpl h T iprop(R ∗ Rh h) inferInstance hT sep_elim_right E e Q hE
  isplitl []
  · isplitl []
    · iexact HR
    · iexact HRh
  · iexact H

/-- A handle that is an existential over persistent handles implements what each of them
implements: the witness is taken from the handle of the linking context, and the implementation
runs with that handle added (`linked_mono_handle`). -/
theorem Implements.exists_handle {A : Type _} {Rh : A → PROP} [∀ a, Persistent (Rh a)]
    (h : ∀ a, C.Implements S d J T₀ (Rh a) J') :
    C.Implements S d J T₀ iprop(∃ a, Rh a) J' := by
  intro T R hR hT hRR E e Q hE
  iintro ⟨#HR, H⟩
  ihave ⟨%a, #Ha⟩ := hRR $$ HR
  iapply pwp_mono_hyp fun _ => linked_mono_handle (R := iprop(R ∗ Rh a)) (R' := R) sep_elim_left
  iapply h a T _ inferInstance hT sep_elim_right E e Q hE
  isplitl []
  · isplitl []
    · iexact HR
    · iexact Ha
  · iexact H

/-- A handle that carries a pure fact implements what the rest of it implements under that
fact. -/
theorem Implements.pure_handle {φ : Prop} (h : φ → C.Implements S d J T₀ R₀ J') :
    C.Implements S d J T₀ iprop(⌜φ⌝ ∗ R₀) J' := by
  intro T R hR hT hRR E e Q hE
  iintro ⟨#HR, H⟩
  ihave ⟨%hφ, -⟩ := hRR $$ HR
  iapply h hφ T R hR hT (hRR.trans sep_elim_right) E e Q hE
  isplitl []
  · iexact HR
  · iexact H

/-- Linking an implementation: a weakest precondition against the interface of `C` over `S`,
with the persistent handles `R` of the invariants named in `T`, at any mask `E`, is one against
the composable residual interface `J'` over `S ∪ T` at the mask `E ∪ T`, if `R` implements `C`.
No condition relates `S`, `E` and `T`. -/
theorem pwp_link_implements [J'.Composable] [Persistent R]
    (h : C.Implements S d C.iface T R J') :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  pwp_link_call_mask_union (h T R inferInstance (NSet.Subset.refl T) .rfl)

/-- `pwp_link_implements` at a mask `E` that contains `T`: the result is at the mask `E`. -/
theorem pwp_link_implements_of_subset [J'.Composable] [Persistent R]
    (h : C.Implements S d C.iface T R J') (hE : NSet.Subset T E) :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ E e Φ :=
  pwp_link_call (h T R inferInstance (NSet.Subset.refl T) .rfl) hE

/-- Partial linking: a weakest precondition against the interface of `C₁ ∪ C₂`, where `R`
implements `C₁` and the first-order `C₂` is contained in the residual interface `J'`, is one
against `J'`. The calls of `C₂` pass through the link. -/
theorem pwp_link_residual [J'.Composable] [Persistent R] [C₂.FirstOrder]
    (h₁ : C₁.Implements S d (C₁ ∪ C₂).iface T R J') (h₂ : C₂.iface ≤ J') :
    R ∗ pwp S d (C₁ ∪ C₂).iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  pwp_link_implements ((h₁.union (Implements.pass h₂)).mono
    (fun _ hk => hk.elim id False.elim) sep_emp.2 (Iface.le_refl J'))

/-- Simultaneous linking: a weakest precondition against the interface of `C₁ ∪ C₂`, where
`R₁` implements `C₁` and `R₂` implements `C₂`, both for clients against `C₁ ∪ C₂` (so a callback
may call both), is one against the residual interface `J'` over `S ∪ (T₁ ∪ T₂)`. -/
theorem pwp_link_union [J'.Composable] [Persistent R₁] [Persistent R₂]
    (h₁ : C₁.Implements S d (C₁ ∪ C₂).iface T₁ R₁ J')
    (h₂ : C₂.Implements S d (C₁ ∪ C₂).iface T₂ R₂ J') :
    iprop(R₁ ∗ R₂) ∗ pwp S d (C₁ ∪ C₂).iface ⊥ E e Φ ⊢
      pwp (NSet.union S (NSet.union T₁ T₂)) d J' ⊥ (NSet.union E (NSet.union T₁ T₂)) e Φ :=
  pwp_link_implements (h₁.union h₂)

/-- `pwp_link_residual` for a client interface written as the union of the two interfaces. -/
theorem pwp_link_residual_iface_union [J'.Composable] [Persistent R] [C₂.FirstOrder]
    (h₁ : C₁.Implements S d (C₁.iface ∪ C₂.iface) T R J') (h₂ : C₂.iface ≤ J') :
    R ∗ pwp S d (C₁.iface ∪ C₂.iface) ⊥ E e Φ ⊢
      pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  (sep_mono_right pwp_iface_union.2).trans <| pwp_link_residual
    (h₁.congr_client union_iface_le iface_union_le) h₂

/-- `pwp_link_union` for a client interface written as the union of the two interfaces. -/
theorem pwp_link_union_iface_union [J'.Composable] [Persistent R₁] [Persistent R₂]
    (h₁ : C₁.Implements S d (C₁.iface ∪ C₂.iface) T₁ R₁ J')
    (h₂ : C₂.Implements S d (C₁.iface ∪ C₂.iface) T₂ R₂ J') :
    iprop(R₁ ∗ R₂) ∗ pwp S d (C₁.iface ∪ C₂.iface) ⊥ E e Φ ⊢
      pwp (NSet.union S (NSet.union T₁ T₂)) d J' ⊥ (NSet.union E (NSet.union T₁ T₂)) e Φ :=
  (sep_mono_right pwp_iface_union.2).trans <| pwp_link_union
    (h₁.congr_client union_iface_le iface_union_le)
    (h₂.congr_client union_iface_le iface_union_le)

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
    (sep_mono_right (C.mono (fun _ => gwp_mono_iface h₂) E e Q)).trans <|
      (h E e Q hE).trans (pwp_mono_hyp fun _ => linked_mono_iface h₁)

/-- The calls of `C` by clients over `S` against `J` are calls of `C'` in the world linked with
the names `T` and the handles `R`: a call at a mask `E` that contains `T` is one of `C'` at the
same mask, with its callbacks moved to the linked family or to weakest preconditions against the
residual interface `J'` with that family as their hypothesis. A specification with callbacks
passes through a link as its shift (`Impl.of_shift`). -/
def Shift (C C' : CallSpec PROP Nm Expr Val) (S : NSet Nm) (d : K → PROP)
    (J : Iface PROP Nm Expr Val) (T : NSet Nm) (R : PROP) (J' : Iface PROP Nm Expr Val) : Prop :=
  ∀ E e Q, NSet.Subset T E →
    R ∗ C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      C'.spec (fun a => iprop(linked S d J T R a ∨
        pwp (NSet.union S T) d J' (linked S d J T R) a.1 a.2.1 a.2.2)) E e Q

variable {C' C₁' C₂' : CallSpec PROP Nm Expr Val}

omit [BIAffine PROP] in
/-- A shifted call specification is implemented by issuing its calls again: if the calls of `C`
shift to calls of `C'` and the residual interface contains the interface of `C'`, then `R`
implements `C`. -/
theorem Impl.of_shift (hs : C.Shift C' S d J T R J') (h : C'.iface ≤ J') :
    C.Impl S d J T R J' :=
  fun E e Q hE => (hs E e Q hE).trans (pwp_call_le h)

/-- A first-order call specification shifts to itself: its calls take no callback. -/
theorem Shift.of_firstOrder [C.FirstOrder] : C.Shift C S d J T R J' :=
  fun E e Q _ => sep_elim_right.trans (FirstOrder.indep _ _ E e Q)

omit [BIAffine PROP] in
/-- The shifts of two call specifications give a shift of their union. -/
theorem Shift.union (h₁ : C₁.Shift C₁' S d J T R J') (h₂ : C₂.Shift C₂' S d J T R J') :
    (C₁ ∪ C₂).Shift (C₁' ∪ C₂') S d J T R J' :=
  fun E e Q hE => sep_or_left.1.trans (or_mono (h₁ E e Q hE) (h₂ E e Q hE))

omit [BIAffine PROP] in
/-- The shifts of the instances of a family give a shift of the family, over the same tokens:
the token of the instance called passes through. -/
theorem Shift.family {H : Type _} {tok : H → PROP} {C C' : H → CallSpec PROP Nm Expr Val}
    (hs : ∀ h, (C h).Shift (C' h) S d J T R J') :
    (CallSpec.family tok C).Shift (CallSpec.family tok C') S d J T R J' :=
  fun E e Q hE => sep_exists_left.1.trans <| exists_mono fun h =>
    sep_left_comm.1.trans (sep_mono_right (hs h E e Q hE))

omit [BIAffine PROP] in
/-- A shift depends on the client interface only up to equivalence. -/
theorem Shift.congr_client (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ J₁) (h : C.Shift C' S d J₁ T R J') :
    C.Shift C' S d J₂ T R J' :=
  fun E e Q hE =>
    (sep_mono_right (C.mono (fun _ => gwp_mono_iface h₂) E e Q)).trans <|
      (h E e Q hE).trans (C'.mono (fun _ => or_mono (linked_mono_iface h₁)
        (pwp_mono_hyp fun _ => linked_mono_iface h₁)) _ _ _)

/-- Partial linking with a shifted residual: a weakest precondition against the interface of
`C₁ ∪ C₂`, where `R` implements `C₁` and the calls of `C₂` shift to calls of `C₂'`, whose
interface the residual interface `J'` contains, is one against `J'`. The calls of `C₂`, callbacks
included, pass through the link as calls of `C₂'`. -/
theorem pwp_link_residual_shift [J'.Composable] [Persistent R]
    (h₁ : C₁.Impl S d (C₁ ∪ C₂).iface T R J') (hs : C₂.Shift C₂' S d (C₁ ∪ C₂).iface T R J')
    (h₂ : C₂'.iface ≤ J') :
    R ∗ pwp S d (C₁ ∪ C₂).iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  pwp_link_call_mask_union (h₁.union (Impl.of_shift hs h₂))

/-- `pwp_link_residual_shift` for a client interface written as the union of the two
interfaces. -/
theorem pwp_link_residual_shift_iface_union [J'.Composable] [Persistent R]
    (h₁ : C₁.Impl S d (C₁.iface ∪ C₂.iface) T R J')
    (hs : C₂.Shift C₂' S d (C₁.iface ∪ C₂.iface) T R J') (h₂ : C₂'.iface ≤ J') :
    R ∗ pwp S d (C₁.iface ∪ C₂.iface) ⊥ E e Φ ⊢
      pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  (sep_mono_right pwp_iface_union.2).trans <| pwp_link_residual_shift
    (h₁.congr_client union_iface_le iface_union_le)
    (hs.congr_client union_iface_le iface_union_le) h₂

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

/-- A specification with a callback at the mask `M` shifts, for every client interface and any
names `T`, to the specification with the callback at the mask `M ∪ T`: the callback is
raised to that mask (`gwp_mask_mono`), and with the handles it makes up the linked family there.
So the handles implement it against the interface of the shifted specification. -/
example {c : Expr} (hc : toVal c = none) {M : NSet Nm} {f : Expr} {v : Val} :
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
      iapply linked_intro (NSet.subset_union_right M T)
      isplitl [HR]
      · iexact HR
      · iapply gwp_mask_mono (NSet.subset_union_left M T)
        iexact H
    · iexact HQ
  exact ⟨hs J', Impl.of_shift (hs _) (Iface.le_refl _)⟩

/-- Linking in the same world: when the names `T` of the library are already in the client's
domain `S`, the linked program is over `S` itself (`S ∪ T = S`), at the client's mask, if that
mask contains `T`. -/
theorem pwp_link_implements_same_world [J'.Composable] [Persistent R]
    (h : C.Implements S d C.iface T R J') (hTS : NSet.Subset T S) (hE : NSet.Subset T E) :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp S d J' ⊥ E e Φ := by
  have hS : NSet.union S T = S := NSet.ext fun k => ⟨fun hk => hk.elim id (hTS k), Or.inl⟩
  exact (pwp_link_implements_of_subset h hE).trans (by rw [hS])

/-! ### Families without ghost state

Two checks that `Implements.family` is usable, with tokens and lookups that need no ghost
state. -/

/-- A family over `Unit` with the trivial token implements what its one instance implements, with
persistent handles: the lookup returns the handles themselves. -/
example [Persistent R₀] (h : C.Implements S d J T₀ R₀ J') :
    (family (fun _ : Unit => iprop(True)) fun _ => C).Implements S d J T₀ R₀ J' :=
  Implements.family (Rh := fun _ => R₀) (fun _ => h) fun _ _ _ _ _ =>
    sep_elim_left.trans fupd_intro

/-- A family whose handles are all given at once, as the conjunction `∀ h, Rh h` of persistent
handles, for any tokens: the lookup projects the handle of the instance out of the
conjunction. -/
example {H : Type _} {tok : H → PROP} {C : H → CallSpec PROP Nm Expr Val} {Rh : H → PROP}
    [∀ h, Persistent (Rh h)] (himpl : ∀ h, (C h).Implements S d J T₀ (Rh h) J') :
    (family tok C).Implements S d J T₀ iprop(∀ h, Rh h) J' :=
  Implements.family himpl fun h _ _ _ _ => sep_elim_left.trans ((forall_elim h).trans fupd_intro)

end CallSpec

/-! ## Handles: an instance of a family, presented by a specification

The bridge `CallSpec.pwp_of_instance` names the instance `h`, and the client's per-instance
interface must be `(C h).iface` itself. A client knows an instance by what it says: the lock `l`
protecting the proposition `P` (`lockIface l P`), where the instance of the static library is the
pair of `l` and an entry `x` of a table whose entry `Res x` is `P` only up to equivalence. An
instance `h` is *presented* by a call specification `C'` when `C'.iface ≤ (C h).iface`; the
*handle* `CallSpec.handle tok C C'` is the token of some instance that `C'` presents. It is
persistent when the tokens are (`CallSpec.persistent_handle`), it is introduced from a token and
the containment (`CallSpec.handle_intro`), and it removes the interface of `C'` from a weakest
precondition against an ambient interface that contains the family (`CallSpec.pwp_of_handle`:
monotonicity in the interface, then `CallSpec.pwp_of_instance`). A call of `C'` given the handle
is a call of the family (`CallSpec.pwp_call_handle`). So client lemmas are stated against every
interface that contains `C'.iface`, and the instance is never named. -/

section handle

variable {S : NSet Nm} {d : K → PROP} {J J' : Iface PROP Nm Expr Val}
  {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}
  {H : Type _} {tok : H → PROP} {C : H → CallSpec PROP Nm Expr Val}
  {C' : CallSpec PROP Nm Expr Val}

omit [BIAffine PROP] [BIUpdate PROP] [ProgramG PROP State Val] in
variable (tok C C') in
/-- The handle of an instance of the family `C` over the tokens `tok`, presented by the call
specification `C'`: the token of some instance `h` whose interface contains the interface of
`C'`. -/
def CallSpec.handle : PROP :=
  iprop(∃ h, tok h ∗ ⌜C'.iface ≤ (C h).iface⌝)

omit [BIAffine PROP] [BIUpdate PROP] [ProgramG PROP State Val] in
/-- The handle, unfolded. -/
theorem CallSpec.handle_eq :
    CallSpec.handle tok C C' = iprop(∃ h, tok h ∗ ⌜C'.iface ≤ (C h).iface⌝) :=
  rfl

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The interface of a call specification is contained in the interface of another whose
specification holds of every call of the first. With `CallSpec.handle_intro`, a handle is
presented by every specification whose calls are calls of the instance. -/
theorem CallSpec.iface_le_of_spec {C₁ C₂ : CallSpec PROP Nm Expr Val}
    (h : ∀ W E e Q, C₁.spec W E e Q ⊢ C₂.spec W E e Q) : C₁.iface ≤ C₂.iface :=
  fun _ _ => exists_mono fun _ => exists_mono fun _ => sep_mono_right (h _ _ _ _)

omit [BIAffine PROP] [BIUpdate PROP] [ProgramG PROP State Val] in
/-- The handle is persistent when the tokens are. -/
instance CallSpec.persistent_handle [∀ h, Persistent (tok h)] :
    Persistent (CallSpec.handle tok C C') := by
  rw [CallSpec.handle_eq]
  infer_instance

omit [BIAffine PROP] [BIUpdate PROP] [ProgramG PROP State Val] in
/-- The token of an instance whose interface contains the interface of `C'` gives the handle
presented by `C'`. -/
theorem CallSpec.handle_intro {h : H} (hle : C'.iface ≤ (C h).iface) :
    tok h ⊢ CallSpec.handle tok C C' := by
  rw [CallSpec.handle_eq]
  iintro Htok
  iexists h
  isplitl [Htok]
  · iexact Htok
  · ipureintro; exact hle

/-- **The bridge from a handle.** Given the handle of an instance presented by `C'`, a weakest
precondition against the interface of `C'` joined with an ambient interface `J'` that contains the
interface of the family (found by instance search) and frames persistent propositions is one
against `J'`, at the same hypothesis: the interface of `C'` grows into that of the instance
(`gwp_mono_iface`), and the token removes it (`CallSpec.pwp_of_instance`). -/
theorem CallSpec.pwp_of_handle [∀ h, Persistent (tok h)] [∀ h, (C h).PersFrame] [J'.PersFrame]
    [Iface.Sub (CallSpec.family tok C).iface J'] :
    CallSpec.handle tok C C' ∗ pwp S d (C'.iface ∪ J') X E e Φ ⊢ pwp S d J' X E e Φ := by
  rw [CallSpec.handle_eq]
  iintro ⟨⟨%h, #Htok, %hle⟩, Hwp⟩
  iapply CallSpec.pwp_of_instance (tok := tok) (C := C) (h := h)
  isplitl []
  · iexact Htok
  · iapply gwp_mono_iface (Iface.union_mono hle (Iface.le_refl J'))
    iexact Hwp

/-- The rule of a call of `C'` given the handle of an instance presented by `C'`, against an
ambient interface that contains the interface of the family (found by instance search): the call
is one of the instance, so one of the family with its token. No framing is needed. -/
theorem CallSpec.pwp_call_handle [Iface.Sub (CallSpec.family tok C).iface J] :
    CallSpec.handle tok C C' ∗
        C'.spec (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) E e Φ ⊢
      pwp S d J X E e Φ := by
  rw [CallSpec.handle_eq]
  iintro ⟨⟨%h, Htok, %hle⟩, Hspec⟩
  iapply iface_pwp (J := J)
  iapply (Iface.Sub.le (J := (CallSpec.family tok C).iface) (J' := J) _ _)
  iapply (CallSpec.family_iface_le (tok := tok) (C := C) _ _)
  iapply Iface.family_intro (tok := tok) (J := fun h => (C h).iface) (h := h)
  isplitl [Htok]
  · iexact Htok
  iapply (hle _ _)
  iapply CallSpec.iface_intro
  iapply CallSpec.mono_post _ (fun _ => gwp_value.trans or_intro_r)
  iexact Hspec

end handle

/-! ## Residual interfaces that keep the names of a library

`CallSpec.pwp_link_residual` leaves a *first-order call specification* in the residual
interface. A general residual interface `J` (one with callbacks, or one that is not a call
specification) passes through the link of a library with the names `T` when its operations at a
mask that contains `T` continue only at masks that contain `T` (`Iface.KeepsNames J T`): the
continuations, with the handles, are then in the linked family (`linked_intro`), and the
operation is issued again against `J` (`CallSpec.pwp_link_residual_names`, which also needs `J` to
frame the persistent handles into its continuations). The empty interface, unions, the
interfaces of first-order call specifications and families keep every set of names
(`Iface.keepsNames_empty`, `Iface.keepsNames_union`, `CallSpec.keepsNames_iface`,
`Iface.keepsNames_family`); the interface of a call specification keeps `T` when its callbacks at
a mask that contains `T` are at masks that contain `T` (`CallSpec.keepsNames_iface_of`). An
interface that hands a callback over at a mask without `T` does not: the callback could call the
library where its invariants cannot be opened. -/

section keepsNames

/-- The operations of `J` at a mask that contains the names `T` continue only at masks that
contain `T`. -/
class Iface.KeepsNames (J : Iface PROP Nm Expr Val) (T : NSet Nm) : Prop where
  /-- The continuations of an operation at a mask that contains `T` are at masks that contain
  `T`. -/
  keeps : ∀ (W : NSet Nm × Expr × (Val → PROP) → PROP) E e Φ, NSet.Subset T E →
    J W (E, e, Φ) ⊢ J (fun a => iprop(⌜NSet.Subset T a.1⌝ ∗ W a)) (E, e, Φ)

variable {T : NSet Nm}

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The empty interface keeps every set of names: it has no operation. -/
instance Iface.keepsNames_empty : (∅ : Iface PROP Nm Expr Val).KeepsNames T :=
  ⟨fun _ _ _ _ _ => .rfl⟩

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The union of two interfaces that keep the names `T` keeps them. -/
instance Iface.keepsNames_union {J₁ J₂ : Iface PROP Nm Expr Val} [h₁ : J₁.KeepsNames T]
    [h₂ : J₂.KeepsNames T] : (J₁ ∪ J₂).KeepsNames T :=
  ⟨fun W E e Φ hE => or_mono (h₁.keeps W E e Φ hE) (h₂.keeps W E e Φ hE)⟩

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The interface of a call specification keeps the names `T` when the callbacks of every call at
a mask that contains `T` are at masks that contain `T`: the continuation of the caller is at the
mask of the call. -/
theorem CallSpec.keepsNames_iface_of {C : CallSpec PROP Nm Expr Val}
    (h : ∀ W E e Q, NSet.Subset T E →
      C.spec W E e Q ⊢ C.spec (fun a => iprop(⌜NSet.Subset T a.1⌝ ∗ W a)) E e Q) :
    C.iface.KeepsNames T :=
  ⟨fun W E e Φ hE => by
    rw [CallSpec.iface_eq, CallSpec.iface_eq]
    refine exists_mono fun ctx => exists_mono fun e' => sep_mono_right ?_
    refine (h W E e' _ hE).trans (C.mono_post fun v => ?_)
    exact (sep_emp.2.trans (sep_mono_right (pure_intro hE))).trans sep_comm.1⟩

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The interface of a first-order call specification keeps every set of names: its only
continuation is the caller's, at the mask of the call. -/
instance CallSpec.keepsNames_iface {C : CallSpec PROP Nm Expr Val} [hC : C.FirstOrder] :
    C.iface.KeepsNames T :=
  CallSpec.keepsNames_iface_of fun W _ _ _ _ => hC.indep W _ _ _ _

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- A family of interfaces that keep the names `T` keeps them. -/
instance Iface.keepsNames_family {H : Type _} {tok : H → PROP} {J : H → Iface PROP Nm Expr Val}
    [hJ : ∀ h, (J h).KeepsNames T] : (Iface.family tok J).KeepsNames T :=
  ⟨fun W E e Φ hE => exists_mono fun h => sep_mono_right ((hJ h).keeps W E e Φ hE)⟩

variable {S : NSet Nm} {d : K → PROP} {C : CallSpec PROP Nm Expr Val} {J : Iface PROP Nm Expr Val}
  {R : PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- **Partial linking with a general residual interface.** A weakest precondition against the
interface of `C` joined with an interface `J`, where `R` implements `C` for clients against that
union with the names `T`, and `J` is composable, frames persistent propositions and keeps the
names `T`, is one against `J` over `S ∪ T`, at a mask that contains `T`. A call of `C` is
implemented (as in `CallSpec.pwp_link_call`); an operation of `J` is issued again, with its
continuations in the linked family. `CallSpec.pwp_link_residual` is the case of a first-order
call specification, with no condition on framing. -/
theorem CallSpec.pwp_link_residual_names [J.Composable] [J.PersFrame] [J.KeepsNames T]
    [Persistent R] (h : C.Impl S d (C.iface ∪ J) T R J) (hE : NSet.Subset T E) :
    R ∗ pwp S d (C.iface ∪ J) ⊥ E e Φ ⊢ pwp (NSet.union S T) d J ⊥ E e Φ := by
  refine pwp_link (fun E e Φ hE => ?_) hE
  rw [Iface.union_apply]
  refine sep_or_left.1.trans (or_elim ?_ ?_)
  · rw [CallSpec.iface_eq]
    iintro ⟨#HR, %ctx, %e₁, %h', H⟩
    obtain ⟨hctx, rfl⟩ := h'
    icases persistent_entails_right (C.not_value _ _ _ _) $$ H with ⟨%hnv, H⟩
    iapply gwp_bind_guarded (J := J) ctx hnv
      (Ψ := fun v => pwp S d (C.iface ∪ J) ⊥ E (ctx (ofVal v)) Φ)
    isplitl [H]
    · iapply h E e₁ _ hE
      isplitr
      · iexact HR
      · iexact H
    · iintro %v Hv
      iapply gwp_base
      iapply linked_intro hE
      isplitl []
      · iexact HR
      · iexact Hv
  · refine (sep_mono_right (Iface.KeepsNames.keeps _ E e Φ hE)).trans <|
      (Iface.PersFrame.pers_frame R _ _).trans <| (J.mono (fun a => ?_) _).trans iface_pwp_coind
    iintro ⟨#HR, %hT, Hwp⟩
    iapply linked_intro hT
    isplitl []
    · iexact HR
    · iexact Hwp

end keepsNames

end NoStepIndex
