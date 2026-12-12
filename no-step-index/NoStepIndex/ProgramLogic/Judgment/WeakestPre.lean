module

public import NoStepIndex.ProgramLogic.Judgment.Core
public import NoStepIndex.ProgramLogic.Judgment.Iface
public import NoStepIndex.ProgramLogic.Judgment.CallSpec
public import NoStepIndex.ProgramLogic.Judgment.Closure
public import NoStepIndex.ProgramLogic.Judgment.Judgment
public import NoStepIndex.ProgramLogic.Judgment.World
public import NoStepIndex.ProgramLogic.Judgment.Call
public import NoStepIndex.ProgramLogic.Judgment.Link
public import NoStepIndex.ProgramLogic.Judgment.Total.Judgment

/-! # Weakest preconditions

The weakest precondition of this development is `gwp S d J r g E e Φ`: over the invariant domain
`S` at the decoder `d`, against the interface `J`, with the coinduction hypotheses `r`, usable at
once, and `g`, usable after a step, at the mask `E`, of the expression `e` with the
postcondition `Φ`. It is generalized parameterized coinduction (`Lattice.gpaco`,
`NoStepIndex/ProgramLogic/Coinduction/GPaco.lean`) of the step functional `wpStep S d J` up to the closure
`wpClo S d`, with no step index and no later. The weakest precondition with the coinduction
hypothesis `X` is `pwp S d J X = gwp S d J ⊥ X`, and a plain specification is at the empty
hypothesis `⊥` (`noHyp`): `pwp S d J ⊥ E e Φ`. Every rule is stated for `gwp`, and `pwp` is
`gwp`, so the rules apply to both; a `pwp_*` rule with a `gwp_*` counterpart is a form that
differs from that rule at `r = ⊥` (an inner weakest precondition at the empty hypothesis, a step
into `X` or `pwp`).

## Interfaces

An *interface* (`Iface`) is the specification of the operations that a program uses without
implementing them: the operations of the components it is linked with later, in the sense of
the interface of a module. (In a kernel, the context switch of the scheduler; for the clients
of a task queue, `put`.) Formally `J W a` reads: "the configuration `a` is at an operation of
the interface, the precondition of that operation holds, and the configurations at which the
program continues afterwards are in the family `W`". An interface is monotone in `W`. The empty
interface `∅` has no operation: a program verified against it is closed.

A step of the weakest precondition (`wpStep S d J`) is, after a masked update, either a step of
the program (the step functional `wpPre S d` of `NoStepIndex/ProgramLogic/Judgment/Core.lean`) or an
operation of the interface. Since the family of the continuations of an operation is the weakest
precondition itself, a specification may hand a weakest precondition over to the component (a
task for a queue, the continuation of a parked thread for a scheduler) and that weakest
precondition may use the same operation again. This is what cannot be said with a closed weakest
precondition: over a cut of the tower, `pwp S d J ⊥` fits at the rank of the cut for every
composable interface that preserves fitting (`fits_pwp_bot`, in
`NoStepIndex/ProgramLogic/Level/WeakestPre.lean`), so it can be stored in an invariant at that rank,
although the code calls operations whose implementation opens that invariant.

## The closure and composable interfaces

Bind (`gwp_bind`, `gwp_bind_wand`), consequence and framing (`gwp_strong_mono`, `gwp_wand`,
`gwp_frame_left`), masked updates (`fupd_gwp`) and the growth of the mask (`gwp_mask_mono`) hold
against every interface and at all hypotheses: they are the closure `wpClo S d` (`bindClo`,
`weakenClo`, `fupdClo`) up to which `gpaco` is taken. Against a *composable* interface
(`Iface.Composable`: an operation may be used under any evaluation context and with any frame,
and the interface is monotone in the mask, `Iface.MaskMono`: an operation at a mask is one at any
larger mask, for continuations that are monotone in the mask) the closure is weakly compatible
with the step (`wpClo_wcompatible`), so the weakest precondition at the empty hypotheses is the
greatest fixed point of the step (`pwp_eq_gfp`), it unfolds (`pwp_unfold`, `pwp_unfold_bot`), a
value has its postcondition (`pwp_value_inv`, for an interface with no operation at a value,
`Iface.NotValue`), and bind holds with a continuation that uses the
guarded hypothesis (`gwp_bind_guarded`). This is what composability is for: the unfolding, the
inversion at a value, guarded bind, and through the unfolding the fitting of the weakest
precondition in the tower (`fits_pwp_bot`). Simulation and linking do not need it. The empty
interface is composable, the union of two composable interfaces is composable, and so is the
interface of a *call specification* (`CallSpec`): a specification of calls in the usual form, a
predicate on the call and its postcondition, closed under evaluation contexts by
`CallSpec.iface` (`CallSpec.gwp_call_le` is the rule of a call).

## Coinduction

`gwp_base` uses the hypothesis `r`; a step (`gwp_step`, `wpPre_gwp`, `iface_gwp`,
`gwp_lift_step`, `gwp_pure_step`) makes the guarded hypothesis `g` usable. `gwp_cofix` adds a
candidate to the guarded hypothesis while proving the candidate, with a Lean-level hypothesis on
the candidate, so that it can be used under any modality; `gwp_cofix_indexed` is its form for an
indexed family, `gwp_coind` its form in the proof mode, `gwp_acc` adds a loop head to the guarded
hypothesis inside a proof, and `gwp_coind_step` is coinduction on the step. For the
parameterized weakest precondition: `pwp_pcoind` proves the configurations of a family at the
empty hypothesis when each of them satisfies `pwp` with the family as its hypothesis, and
`pwp_acc` and `pwp_coind` are `gwp_acc` and `gwp_coind_step` at `r = ⊥`. This is the role of
Löb induction for recursive functions. After a step the guarded hypothesis is usable at once, and
bind is a closure at all hypotheses, so a recursive call is closed by the hypothesis also under an
evaluation context, once the first step of the body has been taken (`gwp_bind`; in HeapLang,
`gwp_rec_reshape` and `gwp_bind_reshape`).

## Simulation

For a map `ρ` into any complete lattice that is a left adjoint (a Galois connection) and maps the
closure into the closure of the target: `gwp_sim`, the image of a weakest precondition at any
hypotheses is below the target if the image of one step from every family `x` is below the
target with the image of `x` as its guarded hypothesis; `pwp_bot_sim`, the image of the weakest
precondition at the empty hypotheses is below the target if the image of one step from that
weakest precondition itself is below the target at every guarded hypothesis that contains its
image. Both hold against every interface: `pwp_bot_sim` needs no compatibility of the closure with
the step, since the weakest precondition at the empty hypotheses is always below the closure of
one step from itself (`Lattice.gpaco_bot_sim`, `NoStepIndex/ProgramLogic/Coinduction/Simulation.lean`). The
corollaries:

* *joint monotonicity* (`gwp_mono_world`, `pwp_mono_world`): the domain, the decoder, the
  interface and the hypotheses grow at once, with `gwp_mask_mono`, `pwp_mono_domain` and
  `pwp_lift_domain`;
* a change of interface under a persistent proposition `P` (`gwp_mono_iface_pers`): when,
  given `P`, every operation of `J` is one of `J'` whose
  continuations receive `P`, then `P` and a weakest precondition against `J` give one against
  `J'`;
* linking (`pwp_link_frame`, `pwp_link`, by `pwp_bot_sim`);
* a hypothesis usable at once is an interface with the constant family of operations
  (`gwp_iff_pwp_const`).

## Linking

Linking is simulation from the client's weakest precondition at the empty hypotheses
(`pwp_bot_sim`): the client's steps move to the larger domain at the same mask, the threads it
forks, which run at the mask `S`, move to the mask `S ∪ T`, and its operations are the
obligations of the implementation. Since the client's judgment is not unfolded as a greatest
fixed point, nothing makes its closure compatible with its step, and two forms result.

`pwp_link_frame`: a weakest precondition against **any** interface `J` over `S`, with persistent
handles `R`, is a weakest precondition against any residual interface `J'` over `S ∪ T` at the
same mask, provided every operation of `J`, at every mask at which `J` offers it, is implemented
over `S ∪ T` at that mask by a weakest precondition whose coinduction hypothesis is the client's
weakest precondition with the handles. An interface whose operations need the names of the
library in the mask says so in its operations.

`pwp_link`: a weakest precondition against an interface `J` that is monotone in the mask
(`Iface.MaskMono`; every composable interface is) over `S`, with the persistent handles `R` of the
invariants named in `T`, at a mask `E` that contains `T`, is a weakest precondition against any
residual interface `J'` over `S ∪ T` at the same mask (against the empty interface, when
everything is linked), provided every operation of `J` at a mask that contains `T` is implemented
over `S ∪ T` at that mask by a weakest precondition whose coinduction hypothesis is the linked
family `linked S d J T R`: client code with the handles, at a mask that contains `T`. An operation
that the client uses at a smaller mask is moved to the larger one by the monotonicity of `J`;
without it the statement is false (the interface whose one operation is `⌜E = ∅⌝` gives a client
judgment for every expression, and an empty obligation at the masks that contain a nonempty `T`).
No condition relates `S` and `T`: the names of the library may be new to the client's world or
already in its domain. A client at any mask `E` is linked at the mask `E ∪ T`
(`pwp_link_mask_union`). After a step, the
implementation may continue as client code in tail position (`linked_intro`) or under an
evaluation context of its own, with a continuation (`linked_intro_ctx`, which is bind); so it may
open the invariants of `T`, store the continuations it was given there, continue as a weakest
precondition it took out of them, and run a callback in the middle of its own code and continue
afterwards. For a call specification the obligation is the usual one, without evaluation contexts:
every call satisfies its specification, for an arbitrary postcondition (`CallSpec.pwp_link_call`,
against a composable residual interface). The algebra of implementations of
`NoStepIndex/ProgramLogic/Judgment/Implements.lean` is stated over it.

## The closed weakest precondition

Against the empty interface and at the empty hypothesis, `pwp S d ∅ ⊥` is a fixed point of the
step functional of the program alone (`pwp_empty_fp`), so the laws of a fixed point of
`NoStepIndex/ProgramLogic/Judgment/Core.lean` (`wpPre_fp_*`) hold of it: adequacy is proved from them, and
the rule of atomic expressions (`gwp_atomic`) is one of them. A total weakest precondition is one
against every interface at all hypotheses (`twp_gwp`).

## Files

* `NoStepIndex/ProgramLogic/Judgment/Core.lean`: the step functional `wpPre` and the laws of its fixed
  points;
* `NoStepIndex/ProgramLogic/Judgment/Iface.lean`: interfaces, their lattice, and the classes
  `Iface.PersFrame`, `Iface.MaskMono`, `Iface.NotValue` and `Iface.Composable`;
* `NoStepIndex/ProgramLogic/Judgment/CallSpec.lean`: call specifications, their interfaces and their algebra;
* `NoStepIndex/ProgramLogic/Judgment/Closure.lean`: one step `wpStep` and the closure `wpClo`, weakly
  compatible with the step against a composable interface;
* `NoStepIndex/ProgramLogic/Judgment/Judgment.lean`: `gwp` and `pwp`, the rules at all hypotheses,
  coinduction, the greatest fixed point against a composable interface, and the closed judgment;
* `NoStepIndex/ProgramLogic/Judgment/World.lean`: simulation, joint monotonicity, the extensions of worlds, a
  change of interface under a persistent proposition, constant interfaces;
* `NoStepIndex/ProgramLogic/Judgment/Call.lean`: the rule of a call, `CallSpec.Callable`;
* `NoStepIndex/ProgramLogic/Judgment/Link.lean`: linking;
* `NoStepIndex/ProgramLogic/Judgment/Total/Judgment.lean`: the total weakest precondition `twp`.

The algebra of implementations (`NoStepIndex/ProgramLogic/Judgment/Implements.lean`) is imported with this
file by `NoStepIndex/ProgramLogic/Judgment/Compose.lean`. -/

