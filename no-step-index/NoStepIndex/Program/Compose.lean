import NoStepIndex.Program.WeakestPre
import NoStepIndex.Program.Implements

/-! # Composition of weakest preconditions

Besides the mask, the weakest precondition `pwp S d J X E e Φ`
(`NoStepIndex/Program/WeakestPre.lean`) has three parameters that describe the context of the
program: the domain `S` of the invariant names that it may use and the decoder `d` that reads
their labels (together, the *world*), and the interface `J` of the operations that it uses
without implementing them. The files below give the composition rules for the three
parameters.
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
precondition is the same, against every interface and at all hypotheses (`gwp_congr_dec`).
The interface alone grows in the same world, at every hypothesis (`pwp_sub_iface`).

## Call specifications

Call specifications (`CallSpec`) have an empty specification and unions (`spec₁ ∨ spec₂`); the
interface of the empty specification is the empty interface and the interface of a union is the
union of the interfaces (`CallSpec.iface_empty`, `CallSpec.iface_union`, so
`CallSpec.gwp_iface_empty`, `CallSpec.gwp_iface_union`). A call specification is *first order* (`CallSpec.FirstOrder`) when it does
not read the family of weakest preconditions: it takes no callback. It *frames persistent
propositions* (`CallSpec.PersFrame`) when a persistent proposition may be framed into that
family; then so does its interface (`CallSpec.persFrame_iface`, `Iface.PersFrame`). The empty
specification, unions, first-order specifications and families over tokens frame persistent
propositions. A call of `C` is an operation of every interface that contains `C.iface`
(`CallSpec.gwp_call_le`, `NoStepIndex/Program/Call.lean`; for `pwp`, `CallSpec.pwp_call_le`
and `CallSpec.pwp_call_sub`).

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
its token (`CallSpec.family_intro`, then the rule of a call of the family), a family of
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
`Iface.composable_family`, `Iface.persFrame_family`); such an interface is linked by `pwp_link`
itself, with an obligation per operation.

**From an instance to its family.** Client lemmas are stated against every interface that
contains the per-instance interface (`[Iface.Sub (queueIface r q) J]`). They carry over to the
static interface unchanged: given the persistent token `tok h`, a weakest precondition against
`J h ∪ J'` is one against `J'` when `J'` contains the family (`gwp_of_instance`; for call
specifications `CallSpec.gwp_of_instance`, with the containment found by instance search). The
containment holds only in the presence of the token, which is carried along the coinduction and
into every callback (`gwp_mono_iface_pers`, `NoStepIndex/Program/World.lean`), so the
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
(`CallSpec.pwp_link_residual`) or a general part that keeps the names of the library remains
(`CallSpec.pwp_link_residual_names_le`), and the simultaneous linking of two implementations
whose callbacks may use both (`CallSpec.pwp_link_union`, and `CallSpec.pwp_link_union_iface_union`
for a client interface written as the union of the two interfaces). A library
that stores callbacks (the task queue) and one that runs callbacks under its own evaluation
context (`withLock`) are linked together in this way in `Examples/TaskQueueWithLock.lean`.

## What the layer does not give

* The decoder cannot vary monotonically, since it occurs on both sides of every masked update.
  The rule for it is agreement on the labels that the names of the domain admit (`DecAgree`,
  `gwp_congr_dec`); libraries with labels of their own compose by being parametric in the
  ambient signature (`NoStepIndex/Tower/Signature.lean`).
* An implementation is stated for one client domain `S`. A client over a smaller domain is first
  weakened to `S` (`pwp_weaken`).
* Libraries that take callbacks and store them at the same rank are linked simultaneously
  (`CallSpec.pwp_link_union`). One after the other is possible when the callbacks shift
  (`CallSpec.Shift`, `CallSpec.Impl.of_shift`) or keep the names of the library
  (`CallSpec.pwp_link_residual_names_le`).
* The total weakest precondition `twp` has no interface.

## Files

* `NoStepIndex/Program/Iface.lean`: the lattice of interfaces, `Iface.Sub`, families of
  interfaces over tokens;
* `NoStepIndex/Program/CallSpec.lean`: the algebra of call specifications (`∅`, `∪`,
  `CallSpec.FirstOrder`, `CallSpec.PersFrame`, families over tokens);
* `NoStepIndex/Program/World.lean`: the monotonicity theorem along extensions of worlds and
  `gwp_congr_dec`;
* `NoStepIndex/Program/Call.lean`: calls against an ambient interface, `CallSpec.Callable`,
  instances of families over tokens, handles;
* `NoStepIndex/Program/Implements.lean`: the algebra of implementations, partial and simultaneous
  linking, residual interfaces that keep the names of a library. -/
