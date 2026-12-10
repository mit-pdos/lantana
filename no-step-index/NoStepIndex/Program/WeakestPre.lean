import NoStepIndex.Program.Core
import NoStepIndex.Fixpoint.Linking

/-! # Weakest preconditions

The weakest precondition of this development is `pwp S d J X E e Φ`: over the invariant domain
`S` at the decoder `d`, against the interface `J`, with the coinduction hypothesis `X`, at the
mask `E`, of the expression `e` with the postcondition `Φ`. It is a greatest fixed point, with no
step index and no later. A plain specification is at the empty hypothesis `⊥` (`noHyp`):
`pwp S d J ⊥ E e Φ`.

## Interfaces

An *interface* (`Iface`) is the specification of the operations that a program uses without
implementing them: the operations of the components it is linked with later, in the sense of
the interface of a module. (In a kernel, the context switch of the scheduler; for the clients
of a task queue, `put`.) Formally `J W a` reads: "the configuration `a` is at an operation of
the interface, the precondition of that operation holds, and the configurations at which the
program continues afterwards are in the family `W`". An interface is monotone in `W`. The empty
interface `∅` has no operation: a program verified against it is closed.

A step of `pwp S d J X` is, after a masked update, either a step of the program (the step
functional `wpPre S d` of `NoStepIndex/Program/Core.lean`) or an operation of the interface,
and its continuations are in the hypothesis `X` or in `pwp S d J X` again (`pwp_unfold`);
`pwp_coind` is coinduction. Since the family of the continuations of an operation is the weakest
precondition itself, a specification may hand a weakest precondition over to the component (a
task for a queue, the continuation of a parked thread for a scheduler) and that weakest
precondition may use the same operation again. This is what cannot be said with a closed weakest
precondition: over a cut of the tower, `pwp S d J X` fits at the rank of the cut for every
interface and hypothesis that preserve fitting (`fits_pwp`, in `NoStepIndex/Tower/Cut.lean`), so
it can be stored in an invariant at that rank, although the code calls operations whose
implementation opens that invariant.

## The coinduction hypothesis

After a step or an operation, a proof may stop at the hypothesis `X` (`wpPre_pwp_coind`,
`iface_pwp_coind`). `pwp_pcoind` proves the configurations of a family at the empty hypothesis
when each of them satisfies `pwp` with the family as its hypothesis, and `pwp_acc` adds a loop
head to the hypothesis inside such a proof: this is the role of Löb induction for recursive
functions. The weakest precondition at the empty hypothesis is one at every hypothesis
(`pwp_of_bot`).

## Rules

* For every interface and every hypothesis: values, masked updates, program steps (`wpPre_pwp`,
  `pwp_lift_step`, `pwp_lift_atomic_step`, `pwp_pure_step`), operations (`iface_pwp`),
  invariants around an atomic expression (`pwp_atomic`), weakening of the interface
  (`pwp_mono_iface`, `pwp_of_empty`) and of the hypothesis (`pwp_mono_hyp`), and total
  correctness (`twp_pwp`).
* A change of interface under a persistent proposition `P` (`pwp_mono_iface_pers`): when, given
  `P`, every operation of `J` is one of `J'` whose continuations receive `P`, then `P` and a
  weakest precondition against `J` give one against `J'`. `P` is carried along the coinduction,
  into the reduct and the forked threads of every step and into the continuations of every
  operation; an interface into whose continuations a persistent proposition may be framed
  *frames persistent propositions* (`Iface.PersFrame`: the empty interface, unions, and the
  interfaces of call specifications that frame them). This is the bridge from a per-instance
  interface to a static family over tokens, under the token (`pwp_of_instance`, in
  `NoStepIndex/Program/Compose.lean`).
* For a *composable* interface (`Iface.Composable`: no operation at a value; an operation may be
  used under any evaluation context and with any frame; an operation at a mask is one at any
  larger mask, for continuations that are monotone in the mask): bind (`pwp_bind`) and the rules
  of consequence and framing (`pwp_strong_mono`, `pwp_wand`, `pwp_frame_left`), whose inner
  weakest precondition is at the empty hypothesis, and *joint monotonicity* (`pwp_mono_world`):
  the domain, the decoder, the interface, the hypothesis and the mask grow at once, with the
  corollaries `pwp_mask_mono`, `pwp_mono_domain` and `pwp_lift_domain`. The empty interface is
  composable, the union of two composable interfaces is composable, and so is the interface of a
  *call specification* (`CallSpec`): a specification of calls in the usual form, a predicate on
  the call and its postcondition, closed under evaluation contexts by `CallSpec.iface`
  (`CallSpec.pwp_call` is the rule of a call).

## Linking

`pwp_link`: a weakest precondition against a composable interface `J` over `S`, with the
persistent handles `R` of the invariants named in `T`, at a mask `E` that contains `T`, is a
weakest precondition against a composable residual interface `J'` over `S ∪ T` at the same mask
(against the empty interface, when everything is linked), provided every operation of `J` at a
mask that contains `T` is implemented over `S ∪ T` at that mask by a weakest precondition whose
coinduction hypothesis is the linked family (`linked`). No condition relates `S` and `T`: the
names of the library may be new to the client's world or already in its domain. The client's
steps move to the larger domain at the same mask, and the threads it forks, which run at the mask
`S`, move to the mask `S ∪ T` by mask monotonicity. A client at any mask `E` is linked at the
mask `E ∪ T` (`pwp_link_mask_union`).

The linked family is a greatest fixed point: client code with the handles, at the mask of the
configuration, either in tail position of the implementation (`linked_intro`) or under an
evaluation context of the implementation with a continuation of the implementation whose
hypothesis is `linked` again (`linked_intro_ctx`). So the implementation may open the invariants
of `T`, store the continuations it was given there, continue as a weakest precondition it took
out of them, and run a callback in the middle of its own code and continue afterwards. For a call
specification the obligation is the usual one, without evaluation contexts: every call satisfies
its specification, for an arbitrary postcondition (`CallSpec.pwp_link_call`). The algebra of
implementations of `NoStepIndex/Program/Compose.lean` is stated over it. The linked family is
monotone in its handles (`linked_mono_handle`): an implementation may gain a persistent handle in
the middle of a call (the handle of one instance of a family over tokens, looked up in a
registry, `CallSpec.Implements.family`) and return to the family of the handles it started with.

## The closed weakest precondition

`cwp` (in `Core.lean`), the greatest fixed point of the program-step functional alone, is an
implementation detail: it is `pwp` against the empty interface at the empty hypothesis
(`pwp_empty`), and adequacy is proved for it.

## The interface as a base hypothesis

The interface need not be built into the step functional. A weakest precondition with a *base
hypothesis* `r`, a family at which a proof may stop (`bwp`), taken at the hypothesis `J W` and
closed by an outer greatest fixed point in `W`, is `pwp` at the empty hypothesis
(`pwp_iff_gfp_bwp`). A logic whose weakest precondition already has such a hypothesis gets the
interface by that definition. -/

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

/-- The interface with one family of configurations at which a proof may stop, whatever the
continuations. -/
def const (r : NSet Nm × Expr × (Val → PROP) → PROP) : Iface PROP Nm Expr Val :=
  ⟨fun _ => r, fun _ _ _ _ => .rfl⟩

/-- The empty interface holds at no configuration. -/
theorem empty_apply {W : NSet Nm × Expr × (Val → PROP) → PROP} {a : NSet Nm × Expr × (Val → PROP)} :
    (∅ : Iface PROP Nm Expr Val) W a = iprop(False) :=
  rfl

/-- An operation of the union of two interfaces is an operation of one of them. -/
theorem union_apply {J₁ J₂ : Iface PROP Nm Expr Val} {W : NSet Nm × Expr × (Val → PROP) → PROP}
    {a : NSet Nm × Expr × (Val → PROP)} : (J₁ ∪ J₂) W a = iprop(J₁ W a ∨ J₂ W a) :=
  rfl

/-- The order on interfaces: `J ≤ J'` when every operation of `J` is one of `J'`, for every
family of continuations. The lattice laws are in `NoStepIndex/Program/Compose.lean`. -/
instance : LE (Iface PROP Nm Expr Val) := ⟨fun J J' => ∀ W a, J W a ⊢ J' W a⟩

/-- The order on interfaces, unfolded. -/
theorem le_def {J J' : Iface PROP Nm Expr Val} : J ≤ J' ↔ ∀ W a, J W a ⊢ J' W a :=
  Iff.rfl

/-- An interface *frames persistent propositions* when a persistent proposition may be framed
into the family of the continuations of every operation: `P ∗ J W a ⊢ J (P ∗ W) a`. The
continuations of an operation then receive a copy of `P`, as the reduct and the forked threads of
a step of the program do (`wpPre_sep_persistent`). The empty interface and unions frame
persistent propositions, and so do the interfaces of call specifications that frame them
(`CallSpec.PersFrame`, in `NoStepIndex/Program/Compose.lean`). It is what carries a persistent
resource along a change of interface (`pwp_mono_iface_pers`). -/
class PersFrame (J : Iface PROP Nm Expr Val) : Prop where
  /-- A persistent proposition is framed into the continuations of an operation. -/
  pers_frame : ∀ (P : PROP) [Persistent P] (W : NSet Nm × Expr × (Val → PROP) → PROP) (a),
    P ∗ J W a ⊢ J (fun a => iprop(P ∗ W a)) a

/-- The empty interface frames persistent propositions: it has no operation. -/
instance persFrame_empty : (∅ : Iface PROP Nm Expr Val).PersFrame :=
  ⟨fun _ _ _ _ => sep_false.1⟩

/-- The union of two interfaces that frame persistent propositions frames them. -/
instance persFrame_union {J₁ J₂ : Iface PROP Nm Expr Val} [h₁ : J₁.PersFrame]
    [h₂ : J₂.PersFrame] : (J₁ ∪ J₂).PersFrame :=
  ⟨fun P _ W a => sep_or_left.1.trans (or_mono (h₁.pers_frame P W a) (h₂.pers_frame P W a))⟩

end Iface

/-! ## The empty hypothesis -/

section noHyp

variable {PROP : Type _} [BI PROP] {Nm Expr Val : Type _}

/-- The empty coinduction hypothesis: no configuration is assumed. -/
abbrev noHyp : NSet Nm × Expr × (Val → PROP) → PROP := fun _ => iprop(False)

end noHyp

/-- `⊥`, the empty coinduction hypothesis (`noHyp`). A plain specification is
`pwp S d J ⊥ E e Φ`. -/
scoped notation "⊥" => noHyp

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

/-! ## The weakest precondition -/

/-- One step of the weakest precondition against the interface `J`, over the domain `S` at the
decoder `d`: after a masked update with an unchanged mask, either a step of the program (the
step functional `wpPre S d`) into the family `W`, or an operation of the interface whose
continuations are in `W`. -/
def wpStep (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val)
    (W : NSet Nm × Expr × (Val → PROP) → PROP) : NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ))

/-- The weakest precondition over the domain `S` at the decoder `d`, against the interface `J`,
with the coinduction hypothesis `X`: the greatest fixed point of `wpStep S d J` in which every
continuation, of a step or of an operation of the interface, may be in `X` instead. At the empty
hypothesis `⊥` it is the plain weakest precondition. -/
def pwp (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val)
    (X : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) :
    PROP :=
  gfp (fun W => wpStep S d J fun a => iprop(X a ∨ W a)) (E, e, Φ)

variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}

section pwp

variable {W X Y : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm} {e e₁ e₂ : Expr}
  {v : Val} {Φ Ψ : Val → PROP}

omit [BIAffine PROP] in
/-- One step of the weakest precondition, at a configuration. -/
theorem wpStep_eq :
    wpStep S d J W (E, e, Φ) = fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ)) :=
  rfl

omit [BIAffine PROP] in
/-- `wpStep` is monotone. -/
theorem wpStep_mono : Mono (wpStep (Expr := Expr) S d J) := by
  rintro X Y h ⟨E, e, Φ⟩
  exact fupd_mono (or_mono (wpPre_mono h _) (J.mono h _))

omit [BIAffine PROP] in
/-- A step of the program is one step of the weakest precondition. -/
theorem wpPre_wpStep : wpPre S d W (E, e, Φ) ⊢ wpStep S d J W (E, e, Φ) :=
  or_intro_l.trans fupd_intro

omit [BIAffine PROP] in
/-- An operation of the interface is one step of the weakest precondition. -/
theorem iface_wpStep : J W (E, e, Φ) ⊢ wpStep S d J W (E, e, Φ) :=
  or_intro_r.trans fupd_intro

omit [BIAffine PROP] in
/-- The operator of `pwp` is monotone. -/
theorem pwpStep_mono :
    Mono (fun W => wpStep (Expr := Expr) S d J fun a => iprop(X a ∨ W a)) :=
  fun _ _ h => wpStep_mono fun a => or_mono .rfl (h a)

omit [BIAffine PROP] in
/-- `pwp` unfolds to one step: a masked update, then a step of the program or an operation of
the interface, continuing in `X` or in `pwp`. -/
theorem pwp_unfold :
    pwp S d J X E e Φ ⊣⊢ fupd S d E E
      iprop(wpPre S d (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ∨
        J (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ)) :=
  gfp_unfold pwpStep_mono _

omit [BIAffine PROP] in
/-- At the empty hypothesis, `pwp` unfolds to one step into itself. -/
theorem pwp_unfold_bot :
    pwp S d J ⊥ E e Φ ⊣⊢ wpStep S d J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) :=
  ⟨pwp_unfold.1.trans (fupd_mono (or_mono (wpPre_mono (fun _ => or_elim false_elim .rfl) _)
      (J.mono (fun _ => or_elim false_elim .rfl) _))),
    (fupd_mono (or_mono (wpPre_mono (fun _ => or_intro_r) _)
      (J.mono (fun _ => or_intro_r) _))).trans pwp_unfold.2⟩

omit [BIAffine PROP] in
/-- `pwp_unfold_bot`, with the step written out. -/
private theorem pwp_bot_elim :
    pwp S d J ⊥ E e Φ ⊢ fupd S d E E
      iprop(wpPre S d (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ∨
        J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ)) :=
  pwp_unfold_bot.1

omit [BIAffine PROP] in
/-- Coinduction for `pwp`, in the strong form: a family `Y` whose configurations continue into
`X`, `Y` or `pwp` is below `pwp`. -/
theorem pwp_coind
    (h : ∀ a, Y a ⊢
      wpStep S d J (fun a => iprop(X a ∨ (Y a ∨ pwp S d J X a.1 a.2.1 a.2.2))) a) :
    Y (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  gfp_coind_strong pwpStep_mono h _

omit [BIAffine PROP] in
/-- Coinduction at the empty hypothesis: a family that is closed under one step is below
`pwp`. -/
theorem pwp_coind_bot (h : ∀ a, X a ⊢ wpStep S d J X a) : X (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ :=
  pwp_coind fun a => (h a).trans (wpStep_mono (fun _ => or_intro_l.trans or_intro_r) a)

omit [BIAffine PROP] in
/-- Strong coinduction at the empty hypothesis: the candidate may fall back on `pwp` itself. -/
theorem pwp_coind_bot_strong
    (h : ∀ a, X a ⊢ wpStep S d J (fun a => iprop(X a ∨ pwp S d J ⊥ a.1 a.2.1 a.2.2)) a) :
    X (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ :=
  pwp_coind fun a => (h a).trans (wpStep_mono (fun _ => or_intro_r) a)

omit [BIAffine PROP] in
/-- `pwp` is monotone in its coinduction hypothesis. -/
theorem pwp_mono_hyp (h : ∀ a, X a ⊢ Y a) : pwp S d J X E e Φ ⊢ pwp S d J Y E e Φ :=
  gfp_mono pwpStep_mono (fun _ a => wpStep_mono (fun a' => or_mono (h a') .rfl) a) _

omit [BIAffine PROP] in
/-- Accumulation into the hypothesis: a family `Y` each of whose configurations satisfies `pwp`
with the hypothesis `X` joined with `Y` satisfies `pwp` with the hypothesis `X`. A loop inside
a proof by `pwp` with hypothesis `X` is proved by taking its loop head as `Y`. -/
theorem pwp_acc
    (h : ∀ a, Y a ⊢ pwp S d J (fun a => iprop(X a ∨ Y a)) a.1 a.2.1 a.2.2) :
    Y (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (h (E, e, Φ)).trans <|
    pwp_coind (Y := fun a => pwp S d J (fun a => iprop(X a ∨ Y a)) a.1 a.2.1 a.2.2)
      fun ⟨_, _, _⟩ => pwp_unfold.1.trans <| wpStep_mono (fun a' =>
        or_elim (or_elim or_intro_l ((h a').trans (or_intro_l.trans or_intro_r)))
          (or_intro_l.trans or_intro_r)) _

omit [BIAffine PROP] in
/-- Parameterized coinduction: if every configuration of `X` satisfies `pwp` with the
hypothesis `X`, every configuration of `X` satisfies `pwp` at the empty hypothesis. -/
theorem pwp_pcoind (h : ∀ a, X a ⊢ pwp S d J X a.1 a.2.1 a.2.2) :
    X (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ :=
  pwp_acc (Y := X) fun a => (h a).trans (pwp_mono_hyp fun _ => or_intro_r)

omit [BIAffine PROP] in
/-- The weakest precondition at the empty hypothesis is one at every hypothesis. -/
theorem pwp_of_bot : pwp S d J ⊥ E e Φ ⊢ pwp S d J X E e Φ :=
  pwp_mono_hyp fun _ => false_elim

omit [BIAffine PROP] in
/-- `pwp` with the weakest precondition at the empty hypothesis as its hypothesis is the weakest
precondition at the empty hypothesis. -/
theorem pwp_idem :
    pwp S d J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Φ ⊢ pwp S d J ⊥ E e Φ :=
  pwp_acc (Y := fun a => pwp S d J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) a.1 a.2.1 a.2.2)
    fun _ => pwp_mono_hyp fun _ => pwp_of_bot.trans or_intro_r

omit [BIAffine PROP] in
/-- A step of the program into `X` or `pwp` is in `pwp`. -/
theorem wpPre_pwp :
    wpPre S d (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ⊢
      pwp S d J X E e Φ :=
  (or_intro_l.trans fupd_intro).trans pwp_unfold.2

omit [BIAffine PROP] in
/-- At the empty hypothesis, a step of the program into `pwp` is in `pwp`. -/
theorem wpPre_pwp_bot :
    wpPre S d (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ :=
  (wpPre_mono (fun _ => or_intro_r) _).trans wpPre_pwp

omit [BIAffine PROP] in
/-- `pwp` is a pre-fixed point of the step functional: the hypothesis of the laws `wpPre_fp_*`
of `NoStepIndex/Program/Core.lean`. -/
theorem wpPre_pwp_fold (a : NSet Nm × Expr × (Val → PROP)) :
    wpPre S d (fun a => pwp S d J X a.1 a.2.1 a.2.2) a ⊢ pwp S d J X a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  exact (wpPre_mono (fun _ => or_intro_r) _).trans wpPre_pwp

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in `X` or `pwp` is in `pwp`. -/
theorem iface_pwp :
    J (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (or_intro_r.trans fupd_intro).trans pwp_unfold.2

omit [BIAffine PROP] in
/-- At the empty hypothesis, an operation of the interface whose continuations are in `pwp` is
in `pwp`. -/
theorem iface_pwp_bot :
    J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ :=
  (J.mono (fun _ => or_intro_r) _).trans iface_pwp

omit [BIAffine PROP] in
/-- A step of the program into the coinduction hypothesis `X` is in `pwp`. -/
theorem wpPre_pwp_coind : wpPre S d X (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (wpPre_mono (fun _ => or_intro_l) _).trans wpPre_pwp

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in the coinduction hypothesis `X` is
in `pwp`. -/
theorem iface_pwp_coind : J X (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (J.mono (fun _ => or_intro_l) _).trans iface_pwp

omit [BIAffine PROP] in
/-- A masked update with an unchanged mask is absorbed by `pwp`. -/
theorem fupd_pwp : fupd S d E E (pwp S d J X E e Φ) ⊢ pwp S d J X E e Φ :=
  ((fupd_mono pwp_unfold.1).trans fupd_trans).trans pwp_unfold.2

omit [BIAffine PROP] in
/-- A value whose postcondition holds after a masked update satisfies `pwp`. -/
theorem pwp_value_fupd : fupd S d E E (Φ v) ⊢ pwp S d J X E (ofVal v : Expr) Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).2.trans wpPre_pwp

omit [BIAffine PROP] in
/-- A value satisfies `pwp` of a postcondition that holds of it. -/
theorem pwp_value : Φ v ⊢ pwp S d J X E (ofVal v : Expr) Φ :=
  fupd_intro.trans pwp_value_fupd

omit [BIAffine PROP] in
/-- The non-value case of a step of the program, as an introduction rule. -/
theorem pwp_lift_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ pwp S d J X E e₂ Φ ∗
          [∗list] ef ∈ efs, pwp S d J X S ef forkPost))) ⊢ pwp S d J X E e Φ :=
  wpPre_fp_fold_none (W := fun a => pwp S d J X a.1 a.2.1 a.2.2) wpPre_pwp_fold h

/-- A step into a value, with the masks unchanged. -/
theorem pwp_lift_atomic_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E E
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d E E iprop(stateInterp σ₂ ∗ (∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
          [∗list] ef ∈ efs, pwp S d J X S ef forkPost))) ⊢ pwp S d J X E e Φ :=
  wpPre_fp_lift_atomic_step (W := fun a => pwp S d J X a.1 a.2.1 a.2.2) wpPre_pwp_fold h

/-- A pure, deterministic step that forks no thread. -/
theorem pwp_lift_pure_det_step [Inhabited State] (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd S d E E (pwp S d J X E e₂ Φ) ⊢ pwp S d J X E e₁ Φ :=
  wpPre_fp_lift_pure_det_step (W := fun a => pwp S d J X a.1 a.2.1 a.2.2) wpPre_pwp_fold
    hsafe hdet

/-- A pure step. -/
theorem pwp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    pwp S d J X E e₂ Φ ⊢ pwp S d J X E e₁ Φ :=
  wpPre_fp_pure_step (W := fun a => pwp S d J X a.1 a.2.1 a.2.2) wpPre_pwp_fold hpure

/-- A sequence of pure steps. -/
theorem pwp_pure_steps [Inhabited State] {n : Nat} (hpure : e₁ -ᵖ->^[n] e₂) :
    pwp S d J X E e₂ Φ ⊢ pwp S d J X E e₁ Φ :=
  wpPre_fp_pure_steps (W := fun a => pwp S d J X a.1 a.2.1 a.2.2) wpPre_pwp_fold hpure

/-- A sequence of pure steps, as given by an instance of `PureExec`. -/
theorem pwp_pure_exec [Inhabited State] {φ : Prop} {n : Nat} [h : PureExec φ n e₁ e₂]
    (hφ : φ) : pwp S d J X E e₂ Φ ⊢ pwp S d J X E e₁ Φ :=
  pwp_pure_steps (h.pureExec hφ)

omit [BIAffine PROP] in
/-- Monotonicity in the interface: a larger interface (one that includes the operations of the
other, pointwise) gives a weaker weakest precondition. -/
theorem pwp_mono_iface {J' : Iface PROP Nm Expr Val} (h : J ≤ J') :
    pwp S d J X E e Φ ⊢ pwp S d J' X E e Φ :=
  gfp_mono pwpStep_mono (fun _ ⟨_, _, _⟩ => fupd_mono (or_mono .rfl (h _ _))) _

omit [BIAffine PROP] in
/-- A weakest precondition against the empty interface is one against any interface. -/
theorem pwp_of_empty : pwp S d ∅ X E e Φ ⊢ pwp S d J X E e Φ :=
  pwp_mono_iface fun _ _ => false_elim

omit [BIAffine PROP] in
/-- A closed parameterized weakest precondition is one against any interface. -/
theorem cpwp_pwp : cpwp S d X E e Φ ⊢ pwp S d J X E e Φ :=
  gfp_mono cpwpPre_mono (fun _ ⟨_, _, _⟩ => or_intro_l.trans fupd_intro) _

omit [BIAffine PROP] in
/-- A closed weakest precondition is a weakest precondition against any interface, at any
hypothesis. -/
theorem cwp_pwp : cwp S d E e Φ ⊢ pwp S d J X E e Φ :=
  cwp_cpwp.trans cpwp_pwp

/-- Against the empty interface and at the empty hypothesis, the weakest precondition is the
closed one. -/
theorem pwp_empty : pwp S d ∅ ⊥ E e Φ ⊣⊢ cwp S d E e Φ := by
  refine ⟨?_, cwp_pwp⟩
  exact cwp_coind (X := fun a => pwp S d ∅ ⊥ a.1 a.2.1 a.2.2)
    fun ⟨_, _, _⟩ => pwp_bot_elim.trans
      ((fupd_mono (or_elim .rfl false_elim)).trans fupd_wpPre)

omit [BIAffine PROP] in
/-- Total correctness gives the weakest precondition against any interface, at any
hypothesis. -/
theorem twp_pwp : twp S d E e Φ ⊢ pwp S d J X E e Φ :=
  twp_cwp.trans cwp_pwp

/-- For an atomic expression the masks may change around it: the invariants are opened before
its step and closed after it. The step is a step of the program, so inside the weakest
precondition is against the empty interface, at the empty hypothesis. -/
theorem pwp_atomic [Atomic (State := State) .WeaklyAtomic e] :
    fupd S d E₁ E₂ (pwp S d ∅ ⊥ E₂ e (fun v => fupd S d E₂ E₁ (Φ v))) ⊢ pwp S d J X E₁ e Φ :=
  (fupd_mono pwp_empty.1).trans (cwp_atomic.trans cwp_pwp)

end pwp

/-! ### Proof-mode instances for `pwp` -/

section pwpProofMode

variable {X : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- `imod` on a masked update with an unchanged mask in a `pwp` goal. -/
instance (priority := high) elimModal_fupd_pwp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false (fupd S d E E P) P (pwp S d J X E e Φ) (pwp S d J X E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_pwp

/-- `imod` on a basic update in a `pwp` goal. -/
instance elimModal_bupd_pwp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false iprop(|==> P) P (pwp S d J X E e Φ) (pwp S d J X E e Φ) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_pwp

/-- `imod` on a mask-changing update in a `pwp` goal at an atomic expression: the goal becomes
the weakest precondition against the empty interface, at the empty hypothesis, at the inner
mask. -/
instance elimModal_fupd_pwp_atomic (p : Bool) (io : InOut) (P : PROP) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (fupd S d E₁ E₂ P) P
      (pwp S d J X E₁ e Φ) (pwp S d ∅ ⊥ E₂ e fun v => fupd S d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans
      (by haveI := h; exact pwp_atomic)

/-- `ihave`/`ispecialize` with a `>` pattern in a `pwp` goal. -/
instance addModal_fupd_pwp (P : PROP) : AddModal (fupd S d E E P) P (pwp S d J X E e Φ) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_pwp

end pwpProofMode

/-! ## Composable interfaces: bind, consequence, framing -/

/-- Evaluation contexts compose. -/
theorem context_comp {K₁ K₂ : Expr → Expr} (h₁ : Context K₁) (h₂ : Context K₂) :
    Context (fun e => K₁ (K₂ e)) where
  toVal_eq_none_fill h := h₁.toVal_eq_none_fill (h₂.toVal_eq_none_fill h)
  primStep_fill h := h₁.primStep_fill (h₂.primStep_fill h)
  primStep_fill_inv h hstep := by
    obtain ⟨e₂, rfl, hstep₂⟩ := h₁.primStep_fill_inv (h₂.toVal_eq_none_fill h) hstep
    obtain ⟨e₃, rfl, hstep₃⟩ := h₂.primStep_fill_inv h hstep₂
    exact ⟨e₃, rfl, hstep₃⟩

/-- A *composable* interface: it has no operation at a value; an operation may be used under
any evaluation context `ctx` and with any frame `F` (the continuations of the operation that are
continuations of the calling thread, at the mask and with the postcondition of the caller, may
instead run under `ctx`, with another postcondition, and carry `F`); and an operation at a mask
is one at any larger mask, for a family of continuations that is monotone in the mask. The
empty interface is composable, so is the union of two composable interfaces, and so is the
interface of a call specification (`CallSpec.iface`). Bind, the rules of consequence and joint
monotonicity hold for composable interfaces. -/
class Iface.Composable (J : Iface PROP Nm Expr Val) : Prop where
  /-- No operation at a value. -/
  not_value : ∀ (W : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (v : Val)
    (Φ : Val → PROP), J W (E, ofVal v, Φ) ⊢ False
  /-- An operation under an evaluation context, with a frame. -/
  ctx_frame : ∀ (ctx : Expr → Expr) [Context ctx] (F : PROP)
    (W : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Ψ Φ : Val → PROP),
    J W (E, e, Ψ) ∗ F ⊢
      J (fun a => iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗ W (E, e', Ψ) ∗ F) ∨ W a)) (E, ctx e, Φ)
  /-- The interface preserves families that are monotone in the mask. -/
  mask_mono : ∀ (W : NSet Nm × Expr × (Val → PROP) → PROP),
    (∀ E E' e Φ, NSet.Subset E E' → W (E, e, Φ) ⊢ W (E', e, Φ)) →
    ∀ E E' e Φ, NSet.Subset E E' → J W (E, e, Φ) ⊢ J W (E', e, Φ)

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The empty interface is composable. -/
instance Iface.composable_empty : (∅ : Iface PROP Nm Expr Val).Composable where
  not_value _ _ _ _ := .rfl
  ctx_frame _ _ _ _ _ _ _ _ := wand_elim false_elim
  mask_mono _ _ _ _ _ _ _ := .rfl

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The union of two composable interfaces is composable. -/
instance Iface.composable_union {J₁ J₂ : Iface PROP Nm Expr Val} [h₁ : J₁.Composable]
    [h₂ : J₂.Composable] : (J₁ ∪ J₂).Composable where
  not_value W E v Φ := or_elim (h₁.not_value W E v Φ) (h₂.not_value W E v Φ)
  ctx_frame ctx _ F W E e Ψ Φ := sep_or_right.1.trans
    (or_mono (h₁.ctx_frame ctx F W E e Ψ Φ) (h₂.ctx_frame ctx F W E e Ψ Φ))
  mask_mono W hW E E' e Φ hE :=
    or_mono (h₁.mask_mono W hW E E' e Φ hE) (h₂.mask_mono W hW E E' e Φ hE)

section composable

variable [J.Composable] {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {v : Val} {Φ Ψ : Val → PROP} {R : PROP}

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- A composable interface has no operation at a value. -/
theorem iface_not_value {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    J W (E, ofVal v, Φ) ⊢ False :=
  Iface.Composable.not_value W E v Φ

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- An operation of a composable interface under an evaluation context, with a frame. -/
theorem iface_ctx_frame (ctx : Expr → Expr) [Context ctx] {F : PROP}
    {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    J W (E, e, Ψ) ∗ F ⊢
      J (fun a => iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗ W (E, e', Ψ) ∗ F) ∨ W a)) (E, ctx e, Φ) :=
  Iface.Composable.ctx_frame State Obs ctx F W E e Ψ Φ

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
include State Obs in
/-- An operation of a composable interface at a mask is one at any larger mask, for a family of
continuations that is monotone in the mask. -/
theorem iface_mask_mono {W : NSet Nm × Expr × (Val → PROP) → PROP} {E' : NSet Nm}
    (hW : ∀ E E' e Φ, NSet.Subset E E' → W (E, e, Φ) ⊢ W (E', e, Φ))
    (hE : NSet.Subset E E') : J W (E, e, Φ) ⊢ J W (E', e, Φ) :=
  Iface.Composable.mask_mono State Obs W hW E E' e Φ hE

omit [BIAffine PROP] in
/-- A value satisfies `pwp` against a composable interface only if its postcondition holds after
a masked update. -/
theorem pwp_value_inv : pwp S d J X E (ofVal v : Expr) Φ ⊢ fupd S d E E (Φ v) := by
  refine pwp_unfold.1.trans ((fupd_mono (or_elim ?_ ?_)).trans fupd_trans)
  · exact (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).1
  · exact iface_not_value.trans false_elim

/-- Bind, with the continuation as a frame: an expression in an evaluation context satisfies
`pwp` if the expression satisfies `pwp` at the empty hypothesis with a postcondition from which
the context continues in `pwp`. (The hypothesis `X` is reached in the context, once the inner
expression is a value.) -/
theorem pwp_bind_wand (ctx : Expr → Expr) [Context ctx] :
    pwp S d J ⊥ E e Ψ ∗ (∀ v, Ψ v -∗ pwp S d J X E (ctx (ofVal v)) Φ) ⊢
      pwp S d J X E (ctx e) Φ := by
  refine Entails.trans ?_ (pwp_coind (Y := fun a => iprop(∃ e Ψ, ⌜a.2.1 = ctx e⌝ ∗
    pwp S d J ⊥ a.1 e Ψ ∗ ∀ v, Ψ v -∗ pwp S d J X a.1 (ctx (ofVal v)) a.2.2)) ?_)
  · iintro ⟨Hwp, HK⟩
    iexists e, Ψ
    isplitr
    · ipureintro; rfl
    isplitl [Hwp]
    · iexact Hwp
    · iexact HK
  rintro ⟨E, e', Φ⟩
  iintro ⟨%e, %Ψ, %he, Hwp, HK⟩
  subst he
  rw [wpStep_eq]
  icases pwp_bot_elim $$ Hwp with Hwp
  imod Hwp
  icases Hwp with (Hwp | HJ)
  · cases h : toVal e with
    | some v =>
      obtain rfl := coe_of_toVal_eq_some h
      rw [wpPre_of_toVal_some h]
      imod Hwp
      ihave Hwp := HK $$ %v Hwp
      icases pwp_unfold.1 $$ Hwp with Hwp
      imod Hwp
      imodintro
      icases Hwp with (Hwp | HJ)
      · ileft
        iapply wpPre_mono (fun _ => or_mono .rfl or_intro_r)
        iexact Hwp
      · iright
        iapply J.mono (fun _ => or_mono .rfl or_intro_r)
        iexact HJ
    | none =>
      imodintro
      ileft
      rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill h), wpPre_of_toVal_none h]
      iintro %σ HSI
      imod Hwp $$ HSI with ⟨%hred, Hwp⟩
      imodintro
      isplitr
      · ipureintro; exact Context.reducible_fill ctx hred
      iintro %obs %e₂' %σ₂ %efs %hstep
      obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv h hstep
      imod Hwp $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, Hwp, Hefs⟩
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [Hwp HK]
      · iright
        ileft
        iexists e₂, Ψ
        isplitr
        · ipureintro; rfl
        isplitl [Hwp]
        · iexact Hwp
        · iexact HK
      · iapply bigSepL_mono (fun _ => (pwp_of_bot (X := X)).trans (or_intro_r.trans or_intro_r))
        iexact Hefs
  · imodintro
    iright
    have hW : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗ pwp S d J ⊥ E e' Ψ ∗
          ∀ v, Ψ v -∗ pwp S d J X E (ctx (ofVal v)) Φ) ∨ pwp S d J ⊥ a.1 a.2.1 a.2.2) ⊢
        iprop(X a ∨ ((∃ e Ψ, ⌜a.2.1 = ctx e⌝ ∗ pwp S d J ⊥ a.1 e Ψ ∗
          ∀ v, Ψ v -∗ pwp S d J X a.1 (ctx (ofVal v)) a.2.2) ∨
            pwp S d J X a.1 a.2.1 a.2.2)) := by
      intro a
      refine or_elim ?_ (pwp_of_bot.trans (or_intro_r.trans or_intro_r))
      iintro ⟨%e', %ha, Hwp, HK⟩
      subst ha
      iright
      ileft
      iexists e', Ψ
      isplitr
      · ipureintro; rfl
      isplitl [Hwp]
      · iexact Hwp
      · iexact HK
    iapply J.mono hW
    iapply iface_ctx_frame (J := J) ctx (W := fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (Ψ := Ψ)
      (F := iprop(∀ v, Ψ v -∗ pwp S d J X E (ctx (ofVal v)) Φ))
    isplitl [HJ]
    · iexact HJ
    · iexact HK

/-- Bind: the weakest precondition of an expression in an evaluation context, from that of the
expression at the empty hypothesis with the context's weakest precondition as its
postcondition. -/
theorem pwp_bind (ctx : Expr → Expr) [Context ctx] :
    pwp S d J ⊥ E e (fun v => pwp S d J X E (ctx (ofVal v)) Φ) ⊢ pwp S d J X E (ctx e) Φ := by
  refine Entails.trans ?_ (pwp_bind_wand (Ψ := fun v => pwp S d J X E (ctx (ofVal v)) Φ) ctx)
  iintro H
  isplitl [H]
  · iexact H
  · iintro %v H
    iexact H

/-- Consequence: the postcondition is weakened through a masked update. -/
theorem pwp_strong_mono :
    pwp S d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ fupd S d E E (Ψ v)) ⊢ pwp S d J X E e Ψ := by
  have h := pwp_bind_wand (S := S) (d := d) (J := J) (X := X) (E := E) (Ψ := Φ) (Φ := Ψ)
    (e := e) id
  simp only [id_eq] at h
  refine Entails.trans ?_ h
  iintro ⟨H, HΦ⟩
  isplitl [H]
  · iexact H
  · iintro %v Hv
    iapply pwp_value_fupd
    iapply HΦ
    iexact Hv

/-- Monotonicity in the postcondition. -/
theorem pwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : pwp S d J ⊥ E e Φ ⊢ pwp S d J X E e Ψ := by
  refine Entails.trans ?_ (pwp_strong_mono (Φ := Φ))
  iintro H
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iapply h v
    iexact Hv

/-- A masked update in the postcondition is absorbed. -/
theorem pwp_fupd : pwp S d J ⊥ E e (fun v => fupd S d E E (Φ v)) ⊢ pwp S d J X E e Φ := by
  refine Entails.trans ?_ (pwp_strong_mono (Φ := fun v => fupd S d E E (Φ v)))
  iintro H
  isplitl [H]
  · iexact H
  · iintro %v Hv
    iexact Hv

/-- The wand rule. -/
theorem pwp_wand : pwp S d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp S d J X E e Ψ := by
  refine Entails.trans ?_ (pwp_strong_mono (Φ := Φ))
  iintro ⟨H, HΦ⟩
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iapply HΦ
    iexact Hv

/-- Framing on the left. -/
theorem pwp_frame_left : R ∗ pwp S d J ⊥ E e Φ ⊢ pwp S d J X E e fun v => iprop(R ∗ Φ v) := by
  refine Entails.trans ?_ (pwp_wand (Φ := Φ))
  iintro ⟨HR, H⟩
  isplitl [H]
  · iexact H
  · iintro %v Hv
    isplitl [HR]
    · iexact HR
    · iexact Hv

/-- Framing on the right. -/
theorem pwp_frame_right : pwp S d J ⊥ E e Φ ∗ R ⊢ pwp S d J X E e fun v => iprop(Φ v ∗ R) := by
  refine Entails.trans ?_ (pwp_wand (Φ := Φ))
  iintro ⟨H, HR⟩
  isplitl [H]
  · iexact H
  · iintro %v Hv
    isplitl [Hv]
    · iexact Hv
    · iexact HR

/-- Bind with a `pwp` inside, for a coinduction hypothesis that is closed under the evaluation
context: the expression `e`, which is not a value, satisfies `pwp` with a postcondition `Ψ` from
which the context is in `X`; a configuration of `X` with the postcondition `Ψ` gives one under
the context (`hX`), and `X` absorbs masked updates (`hXf`). The inner proof may stop at `X` at
any point of `e`, and at the return of `e`. This is the rule by which the implementation of a
call is linked under the evaluation context of its caller. -/
theorem pwp_bind_pwp (ctx : Expr → Expr) [Context ctx] (he : toVal e = none)
    (hX : ∀ e', X (E, e', Ψ) ⊢ X (E, ctx e', Φ))
    (hXf : ∀ e', fupd S d E E (X (E, e', Φ)) ⊢ X (E, e', Φ)) :
    pwp S d J X E e Ψ ∗ (∀ v, Ψ v -∗ X (E, ctx (ofVal v), Φ)) ⊢ pwp S d J X E (ctx e) Φ := by
  refine Entails.trans ?_ (pwp_coind (Y := fun a => iprop(∃ e,
    ⌜a = (E, ctx e, Φ) ∧ toVal e = none⌝ ∗ pwp S d J X E e Ψ ∗
      ∀ v, Ψ v -∗ X (E, ctx (ofVal v), Φ))) ?_)
  · iintro ⟨Hwp, HK⟩
    iexists e
    isplitr
    · ipureintro; exact ⟨rfl, he⟩
    isplitl [Hwp]
    · iexact Hwp
    · iexact HK
  -- A value in the context: its postcondition gives `X` after a masked update.
  have hval : ∀ v : Val, pwp S d J X E (ofVal v : Expr) Ψ ∗
      (∀ v, Ψ v -∗ X (E, ctx (ofVal v), Φ)) ⊢ fupd S d E E (X (E, ctx (ofVal v), Φ)) := by
    intro v
    iintro ⟨Hwp, HK⟩
    imod pwp_value_inv $$ Hwp with Hwp
    imodintro
    iapply HK
    iexact Hwp
  have hforks : ∀ efs : List Expr,
      ([∗list] ef ∈ efs, iprop(X (S, ef, forkPost) ∨ pwp S d J X S ef forkPost)) ⊢
      [∗list] ef ∈ efs, iprop(X (S, ef, forkPost) ∨
        ((∃ e, ⌜(S, ef, (forkPost : Val → PROP)) = (E, ctx e, Φ) ∧ toVal e = none⌝ ∗
          pwp S d J X E e Ψ ∗ ∀ v, Ψ v -∗ X (E, ctx (ofVal v), Φ)) ∨
          pwp S d J X S ef forkPost)) := fun _ =>
    bigSepL_mono fun _ => or_mono .rfl or_intro_r
  rintro ⟨E', e', Φ'⟩
  iintro ⟨%e, %ha, Hwp, HK⟩
  obtain ⟨ha, he⟩ := ha
  cases ha
  rw [wpStep_eq]
  icases pwp_unfold.1 $$ Hwp with Hwp
  imod Hwp
  imodintro
  icases Hwp with (Hwp | HJ)
  · ileft
    rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill he), wpPre_of_toVal_none he]
    iintro %σ HSI
    imod Hwp $$ HSI with ⟨%hred, Hwp⟩
    imodintro
    isplitr
    · ipureintro; exact Context.reducible_fill ctx hred
    iintro %obs %e₂' %σ₂ %efs %hstep
    obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv he hstep
    imod Hwp $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, Hwp, Hefs⟩
    ihave Hefs := hforks efs $$ Hefs
    icases Hwp with (HX | Hwp)
    · imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [HX]
      · ileft
        iapply hX
        iexact HX
      · iexact Hefs
    · cases h₂ : toVal e₂ with
      | none =>
        imodintro
        isplitl [HSI]
        · iexact HSI
        isplitl [Hwp HK]
        · iright
          ileft
          iexists e₂
          isplitr
          · ipureintro; exact ⟨rfl, h₂⟩
          isplitl [Hwp]
          · iexact Hwp
          · iexact HK
        · iexact Hefs
      | some v =>
        obtain rfl := coe_of_toVal_eq_some h₂
        imod hval v $$ [Hwp HK] with HX
        · isplitl [Hwp]
          · iexact Hwp
          · iexact HK
        imodintro
        isplitl [HSI]
        · iexact HSI
        isplitl [HX]
        · ileft
          iexact HX
        · iexact Hefs
  · iright
    have hW : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗
          (X (E, e', Ψ) ∨ pwp S d J X E e' Ψ) ∗ ∀ v, Ψ v -∗ X (E, ctx (ofVal v), Φ)) ∨
          (X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) ⊢
        iprop(X a ∨ ((∃ e, ⌜a = (E, ctx e, Φ) ∧ toVal e = none⌝ ∗ pwp S d J X E e Ψ ∗
          ∀ v, Ψ v -∗ X (E, ctx (ofVal v), Φ)) ∨ pwp S d J X a.1 a.2.1 a.2.2)) := by
      intro a
      refine or_elim ?_ (or_mono .rfl or_intro_r)
      iintro ⟨%e', %ha, Hwp, HK⟩
      subst ha
      icases Hwp with (HX | Hwp)
      · ileft
        iapply hX
        iexact HX
      · cases h₂ : toVal e' with
        | none =>
          iright
          ileft
          iexists e'
          isplitr
          · ipureintro; exact ⟨rfl, h₂⟩
          isplitl [Hwp]
          · iexact Hwp
          · iexact HK
        | some v =>
          obtain rfl := coe_of_toVal_eq_some h₂
          ileft
          iapply hXf
          iapply hval v
          isplitl [Hwp]
          · iexact Hwp
          · iexact HK
    iapply J.mono hW
    iapply iface_ctx_frame (J := J) ctx
      (W := fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (Ψ := Ψ)
      (F := iprop(∀ v, Ψ v -∗ X (E, ctx (ofVal v), Φ)))
    isplitl [HJ]
    · iexact HJ
    · iexact HK

end composable

/-! ## Joint monotonicity

For a composable interface the weakest precondition is monotone in its whole world at once: the
domain may grow, the decoder may change as long as every masked update stays one, the interface
and the hypothesis may be weakened, and the mask may grow. Forked threads run at the mask of
the domain, which grows with it. -/

section world

variable [J.Composable] {X : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm}
  {e : Expr} {Φ : Val → PROP}

/-- Joint monotonicity: a weakest precondition over the domain `S` at the decoder `d`, against
the composable interface `J`, with the hypothesis `X`, at the mask `E`, is one over a larger
domain `S'` at a decoder `d'` whose masked updates include those of `d` (`hfupd`), against an
interface `J'` that includes `J` (`hJ`), with a hypothesis `X'` that includes `X` at every
larger mask (`hX`), at a larger mask `E'`. -/
theorem pwp_mono_world {S' : NSet Nm} {d' : K → PROP}
    {J' : Iface PROP Nm Expr Val} {X' : NSet Nm × Expr × (Val → PROP) → PROP} {E' : NSet Nm}
    (hS : NSet.Subset S S')
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hJ : ∀ W a, J W a ⊢ J' W a)
    (hX : ∀ E E' e Φ, NSet.Subset E E' → X (E, e, Φ) ⊢ X' (E', e, Φ))
    (hE : NSet.Subset E E') :
    pwp S d J X E e Φ ⊢ pwp S' d' J' X' E' e Φ := by
  -- The continuations of a step of the left side, at a smaller mask, are continuations of a
  -- step of the right side.
  have hW : ∀ E₀ E₁ e Φ, NSet.Subset E₀ E₁ →
      iprop(X (E₀, e, Φ) ∨ pwp S d J X E₀ e Φ) ⊢
        iprop(X' (E₁, e, Φ) ∨ ((∃ E, ⌜NSet.Subset E E₁⌝ ∗ pwp S d J X E e Φ) ∨
          pwp S' d' J' X' E₁ e Φ)) := by
    intro E₀ E₁ e Φ h
    iintro (HX | H)
    · ileft
      iapply hX _ _ _ _ h
      iexact HX
    · iright
      ileft
      iexists E₀
      isplitr
      · ipureintro; exact h
      · iexact H
  -- The continuations of the left side, closed upwards in the mask.
  have hup : ∀ E₀ E₁ e Φ, NSet.Subset E₀ E₁ →
      iprop(∃ E, ⌜NSet.Subset E E₀⌝ ∗ (X (E, e, Φ) ∨ pwp S d J X E e Φ)) ⊢
        iprop(∃ E, ⌜NSet.Subset E E₁⌝ ∗ (X (E, e, Φ) ∨ pwp S d J X E e Φ)) := by
    intro E₀ E₁ e Φ h
    iintro ⟨%E, %hE, H⟩
    iexists E
    isplitr
    · ipureintro; exact hE.trans h
    · iexact H
  have hstep : ∀ E₀ E₁ e Φ, NSet.Subset E₀ E₁ → pwp S d J X E₀ e Φ ⊢
      wpStep S' d' J' (fun a => iprop(X' a ∨ ((∃ E, ⌜NSet.Subset E a.1⌝ ∗
        pwp S d J X E a.2.1 a.2.2) ∨ pwp S' d' J' X' a.1 a.2.1 a.2.2))) (E₁, e, Φ) := by
    intro E₀ E₁ e Φ h
    refine pwp_unfold.1.trans ((hfupd _ _ _).trans ((fupd_mask_mono h).trans
      (fupd_mono (or_mono ?_ ?_))))
    · exact wpPre_mono_world hfupd h (fun e Φ => hW _ _ e Φ h) (fun e Φ => hW _ _ e Φ hS)
    · refine (J.mono (fun a => ?_) _).trans ((iface_mask_mono (W := fun a =>
        iprop(∃ E, ⌜NSet.Subset E a.1⌝ ∗ (X (E, a.2.1, a.2.2) ∨ pwp S d J X E a.2.1 a.2.2)))
        (fun _ _ _ _ h' => hup _ _ _ _ h') h).trans ((J.mono (fun a => ?_) _).trans (hJ _ _)))
      · iintro H
        iexists a.1
        isplitr
        · ipureintro; exact NSet.Subset.refl _
        · iexact H
      · iintro ⟨%E, %hE, H⟩
        iapply hW _ _ _ _ hE
        iexact H
  refine Entails.trans ?_ (pwp_coind (Y := fun a => iprop(∃ E, ⌜NSet.Subset E a.1⌝ ∗
    pwp S d J X E a.2.1 a.2.2)) ?_)
  · iintro H
    iexists E
    isplitr
    · ipureintro; exact hE
    · iexact H
  rintro ⟨E₁, e, Φ⟩
  iintro ⟨%E₀, %h, H⟩
  iapply hstep _ _ _ _ h
  iexact H

/-- The mask may grow. -/
theorem pwp_mask_mono (hE : NSet.Subset E₁ E₂) : pwp S d J ⊥ E₁ e Φ ⊢ pwp S d J ⊥ E₂ e Φ :=
  pwp_mono_world (NSet.Subset.refl S) (fun _ _ _ => .rfl) (fun _ _ => .rfl)
    (fun _ _ _ _ _ => .rfl) hE

variable {S' : NSet Nm} in
/-- A weakest precondition over a domain is one over any larger domain. -/
theorem pwp_mono_domain (h : NSet.Subset S S') : pwp S d J ⊥ E e Φ ⊢ pwp S' d J ⊥ E e Φ :=
  pwp_mono_world h (fun _ _ _ => fupd_mono_domain h) (fun _ _ => .rfl) (fun _ _ _ _ _ => .rfl)
    (NSet.Subset.refl E)

/-- Reuse over a larger domain (note 1, §5): a weakest precondition over the domain `S` is one
over any enlargement `S ∪ T`, at any enlargement `E ∪ F` of the mask. Forked threads go from
the mask `S` to the mask `S ∪ T`. -/
theorem pwp_lift_domain {T F : NSet Nm} :
    pwp S d J ⊥ E e Φ ⊢ pwp (NSet.union S T) d J ⊥ (NSet.union E F) e Φ :=
  pwp_mono_domain (fun _ hk => Or.inl hk) |>.trans (pwp_mask_mono fun _ hk => Or.inl hk)

end world

/-! ## Call specifications -/

/-- A *call specification*: the specification of the operations of a component in the usual
form of a specification of calls. `C W E e Q` says that the expression `e` is a call of an
operation at the mask `E`, that its precondition holds, and that it returns values that satisfy
`Q`. The family `W` gives the weakest preconditions that the specification mentions (a callback
handed to the component is `W` at the configuration of the callback). -/
structure CallSpec (PROP : Type _) [BI PROP] (Nm Expr Val : Type _)
    {State Obs : Type _} [Language Expr State Obs Val] where
  /-- The specification. -/
  spec : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm → Expr → (Val → PROP) → PROP
  /-- A call specification is monotone in the family of weakest preconditions. -/
  mono : ∀ ⦃W W' : NSet Nm × Expr × (Val → PROP) → PROP⦄, (∀ a, W a ⊢ W' a) →
    ∀ E e Q, spec W E e Q ⊢ spec W' E e Q
  /-- The postcondition of a call may be weakened by a wand. -/
  wand : ∀ W E e (Q Q' : Val → PROP), spec W E e Q ∗ (∀ v, Q v -∗ Q' v) ⊢ spec W E e Q'
  /-- A call is not a value. -/
  not_value : ∀ W E e Q, spec W E e Q ⊢ ⌜toVal e = none⌝
  /-- A call at a mask is a call at any larger mask. -/
  mask_mono : ∀ W E E' e Q, NSet.Subset E E' → spec W E e Q ⊢ spec W E' e Q

namespace CallSpec

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The postcondition of a call may be weakened. -/
theorem mono_post (C : CallSpec PROP Nm Expr Val)
    {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Q Q' : Val → PROP}
    (h : ∀ v, Q v ⊢ Q' v) : C.spec W E e Q ⊢ C.spec W E e Q' :=
  (sep_emp.2.trans (sep_mono_right
    (forall_intro fun v => wand_intro (emp_sep.1.trans (h v))))).trans (C.wand W E e Q Q')

/-- The interface of a call specification: an operation is a call in an evaluation context,
which continues with the returned value in that context. -/
def iface (C : CallSpec PROP Nm Expr Val) : Iface PROP Nm Expr Val where
  op W a := iprop(∃ (ctx : Expr → Expr) (e : Expr), ⌜Context ctx ∧ a.2.1 = ctx e⌝ ∗
    C.spec W a.1 e (fun v => W (a.1, ctx (ofVal v), a.2.2)))
  mono := by
    intro W W' h a
    refine exists_mono fun ctx => exists_mono fun e => sep_mono_right ?_
    exact (C.mono h _ _ _).trans (C.mono_post fun v => h _)

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The interface of a call specification, at a configuration. -/
theorem iface_eq (C : CallSpec PROP Nm Expr Val) {W : NSet Nm × Expr × (Val → PROP) → PROP}
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    C.iface W (E, e, Φ) = iprop(∃ (ctx : Expr → Expr) (e' : Expr), ⌜Context ctx ∧ e = ctx e'⌝ ∗
      C.spec W E e' (fun v => W (E, ctx (ofVal v), Φ))) :=
  rfl

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The interface of a call specification is composable. -/
instance composable_iface (C : CallSpec PROP Nm Expr Val) : C.iface.Composable where
  not_value W E v Φ := by
    rw [iface_eq]
    iintro ⟨%ctx, %e, %h, H⟩
    obtain ⟨hctx, he⟩ := h
    icases C.not_value _ _ _ _ $$ H with %hnv
    have := hctx.toVal_eq_none_fill hnv
    rw [← he, toVal_coe] at this
    exact nomatch this
  ctx_frame ctx hctx F W E e Ψ Φ := by
    rw [iface_eq, iface_eq]
    iintro ⟨⟨%ctx₁, %e₁, %h, H⟩, HF⟩
    obtain ⟨hctx₁, rfl⟩ := h
    iexists (fun x => ctx (ctx₁ x)), e₁
    isplitr
    · ipureintro; exact ⟨context_comp hctx hctx₁, rfl⟩
    iapply C.mono (W := W) (fun _ => or_intro_r)
    iapply C.wand
    isplitl [H]
    · iexact H
    · iintro %v Hv
      ileft
      iexists ctx₁ (ofVal v)
      isplitr
      · ipureintro; rfl
      isplitl [Hv]
      · iexact Hv
      · iexact HF
  mask_mono W hW E E' e Φ hE := by
    rw [iface_eq, iface_eq]
    exact exists_mono fun _ => exists_mono fun e' => sep_mono_right
      ((C.mask_mono W E E' e' _ hE).trans (C.mono_post fun _ => hW _ _ _ _ hE))

variable {C : CallSpec PROP Nm Expr Val} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- A call at the top of the expression, continuing at the returned value, is an operation of
the interface of the call specification. -/
theorem iface_intro {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    C.spec W E e (fun v => W (E, ofVal v, Φ)) ⊢ C.iface W (E, e, Φ) := by
  rw [iface_eq]
  iintro H
  iexists (fun x => x), e
  isplitr
  · ipureintro; exact ⟨instContext_id, rfl⟩
  · iexact H

omit [BIAffine PROP] in
/-- The rule of a call: a call that satisfies the call specification with the postcondition `Φ`
satisfies `pwp` against the interface of the specification; the weakest preconditions that the
specification mentions may be the coinduction hypothesis. -/
theorem pwp_call {X : NSet Nm × Expr × (Val → PROP) → PROP} :
    C.spec (fun a => iprop(X a ∨ pwp S d C.iface X a.1 a.2.1 a.2.2)) E e Φ ⊢
      pwp S d C.iface X E e Φ :=
  (C.mono_post fun _ => pwp_value.trans or_intro_r).trans <|
    (iface_intro (W := fun a => iprop(X a ∨ pwp S d C.iface X a.1 a.2.1 a.2.2))).trans iface_pwp

omit [BIAffine PROP] in
/-- The rule of a call at the empty hypothesis: the weakest preconditions that the specification
mentions are at the empty hypothesis. -/
theorem pwp_call_bot :
    C.spec (fun a => pwp S d C.iface ⊥ a.1 a.2.1 a.2.2) E e Φ ⊢ pwp S d C.iface ⊥ E e Φ :=
  (C.mono (fun _ => or_intro_r) _ _ _).trans pwp_call

end CallSpec

/-! ## Linking

The coinduction hypothesis of linking is the *linked family* `linked`, a greatest fixed point.
Its configurations are client code in the world linked with the names `T` and the handles `R`:
the mask of the configuration contains `T`, and the client code runs at that mask. After a masked
update, a configuration of `linked` is client code against `J` over `S` with the handles, in
tail position of the implementation (`linked_intro`), or client code with the handles under an
evaluation context of the implementation, together with a continuation of the implementation for
the values that the client code returns (`linked_intro_ctx`). The continuation is a weakest
precondition whose hypothesis is `linked` again, so the implementation may run a callback in the
middle of its code, continue, and run client code again, in a loop as well.

* The bind rules from one coinduction hypothesis to another, with a frame: `pwp_bind_frame`
  (the return of the inner expression continues as a weakest precondition) and
  `pwp_bind_pwp_frame` (it continues in the hypothesis, after a step).
* `linked` is closed under the evaluation contexts of the implementation, with a continuation
  (`linked_ctx`), and under those of a composable client, for a postcondition that is the
  client's weakest precondition of the context (`linked_bind_client`). It absorbs masked updates
  (`fupd_linked`) and is monotone in the client interface, in the residual interface and in the
  handles (`linked_mono_iface`, `linked_mono_residual`, `linked_mono_handle`). The last lets an
  implementation that gained a persistent handle in the middle of a call (looked up under a
  masked update) return to the family of the handles it started with.
* A step of the client with the handles is a step over `S ∪ T` into `linked`, at the same mask
  (`wpPre_linked`); forked client threads go from the mask `S` to the mask `S ∪ T`.
* `pwp_link` is the linking theorem, `pwp_link_mask_union` its form for a client at any mask;
  `CallSpec.pwp_link_call` is its form for a call specification, with one obligation per call and
  no evaluation context of the client.

Three features of the definition are forced by the client's context of a call. Putting a
configuration under that context composes its continuation with client code, which is a
weakest precondition only at a hypothesis that contains client code in tail position: a
continuation at the empty hypothesis would not do. A continuation that is a value would return
into client code with no step of the implementation in between, so the evaluation contexts of the
implementation are not values at values (the return of client code in tail position is the first
disjunct). And the masked update in front lets the family absorb the masked update that a
returned value carries (`pwp_value_inv`). -/

section bindFrame

variable [J.Composable] {X X' : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {Φ Ψ : Val → PROP} {F : PROP}

/-- Bind with a frame, from one coinduction hypothesis to another: an expression in an
evaluation context satisfies `pwp` with the hypothesis `X'` if the expression satisfies `pwp`
with the hypothesis `X`, below `X'` (`hXX`), and the frame `F` turns a configuration of `X` with
the postcondition `Ψ` into one of `X'` under the context (`hX`) and a returned value into the
weakest precondition of the context (`hv`). -/
theorem pwp_bind_frame (ctx : Expr → Expr) [Context ctx] (hXX : ∀ a, X a ⊢ X' a)
    (hX : ∀ e', iprop(X (E, e', Ψ) ∗ F) ⊢ X' (E, ctx e', Φ))
    (hv : ∀ v, iprop(Ψ v ∗ F) ⊢ pwp S d J X' E (ctx (ofVal v)) Φ) :
    pwp S d J X E e Ψ ∗ F ⊢ pwp S d J X' E (ctx e) Φ := by
  refine Entails.trans ?_ (pwp_coind (Y := fun a => iprop(∃ e,
    ⌜a = (E, ctx e, Φ)⌝ ∗ pwp S d J X E e Ψ ∗ F)) ?_)
  · iintro ⟨Hwp, HF⟩
    iexists e
    isplitr
    · ipureintro; rfl
    isplitl [Hwp]
    · iexact Hwp
    · iexact HF
  have hforks : ∀ efs : List Expr,
      ([∗list] ef ∈ efs, iprop(X (S, ef, forkPost) ∨ pwp S d J X S ef forkPost)) ⊢
      [∗list] ef ∈ efs, iprop(X' (S, ef, forkPost) ∨
        ((∃ e, ⌜(S, ef, (forkPost : Val → PROP)) = (E, ctx e, Φ)⌝ ∗
          pwp S d J X E e Ψ ∗ F) ∨ pwp S d J X' S ef forkPost)) := fun _ =>
    bigSepL_mono fun _ => or_mono (hXX _) ((pwp_mono_hyp hXX).trans or_intro_r)
  rintro ⟨E', e', Φ'⟩
  iintro ⟨%e, %ha, Hwp, HF⟩
  cases ha
  rw [wpStep_eq]
  icases pwp_unfold.1 $$ Hwp with Hwp
  imod Hwp
  icases Hwp with (Hwp | HJ)
  · cases h : toVal e with
    | some v =>
      obtain rfl := coe_of_toVal_eq_some h
      rw [wpPre_of_toVal_some h]
      imod Hwp
      ihave Hwp := hv v $$ [Hwp HF]
      · isplitl [Hwp]
        · iexact Hwp
        · iexact HF
      icases pwp_unfold.1 $$ Hwp with Hwp
      imod Hwp
      imodintro
      icases Hwp with (Hwp | HJ)
      · ileft
        iapply wpPre_mono (fun _ => or_mono .rfl or_intro_r)
        iexact Hwp
      · iright
        iapply J.mono (fun _ => or_mono .rfl or_intro_r)
        iexact HJ
    | none =>
      imodintro
      ileft
      rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill h), wpPre_of_toVal_none h]
      iintro %σ HSI
      imod Hwp $$ HSI with ⟨%hred, Hwp⟩
      imodintro
      isplitr
      · ipureintro; exact Context.reducible_fill ctx hred
      iintro %obs %e₂' %σ₂ %efs %hstep
      obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv h hstep
      imod Hwp $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, Hwp, Hefs⟩
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [Hwp HF]
      · icases Hwp with (HX | Hwp)
        · ileft
          iapply hX
          isplitl [HX]
          · iexact HX
          · iexact HF
        · iright
          ileft
          iexists e₂
          isplitr
          · ipureintro; rfl
          isplitl [Hwp]
          · iexact Hwp
          · iexact HF
      · iapply hforks efs
        iexact Hefs
  · imodintro
    iright
    have hW : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗
          (X (E, e', Ψ) ∨ pwp S d J X E e' Ψ) ∗ F) ∨
          (X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) ⊢
        iprop(X' a ∨ ((∃ e, ⌜a = (E, ctx e, Φ)⌝ ∗ pwp S d J X E e Ψ ∗ F) ∨
          pwp S d J X' a.1 a.2.1 a.2.2)) := by
      intro a
      refine or_elim ?_ (or_mono (hXX a) ((pwp_mono_hyp hXX).trans or_intro_r))
      iintro ⟨%e', %ha, Hwp, HF⟩
      subst ha
      icases Hwp with (HX | Hwp)
      · ileft
        iapply hX
        isplitl [HX]
        · iexact HX
        · iexact HF
      · iright
        ileft
        iexists e'
        isplitr
        · ipureintro; rfl
        isplitl [Hwp]
        · iexact Hwp
        · iexact HF
    iapply J.mono hW
    iapply iface_ctx_frame (J := J) ctx
      (W := fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (Ψ := Ψ) (F := F)
    isplitl [HJ]
    · iexact HJ
    · iexact HF

/-- Bind with a frame, from one coinduction hypothesis to another, for a return into the
hypothesis: the expression `e`, which is not a value, satisfies `pwp` with the hypothesis `X`,
below `X'` (`hXX`); with the frame `F`, a configuration of `X` with the postcondition `Ψ` gives
one of `X'` under the context (`hX`), a returned value gives a configuration of `X'` under the
context after a masked update (`hval`), and `X'` absorbs masked updates (`hXf`). The return of
`e` is reached by a step, which the configuration of `X'` follows. -/
theorem pwp_bind_pwp_frame (ctx : Expr → Expr) [Context ctx] (he : toVal e = none)
    (hXX : ∀ a, X a ⊢ X' a)
    (hX : ∀ e', iprop(X (E, e', Ψ) ∗ F) ⊢ X' (E, ctx e', Φ))
    (hval : ∀ v, iprop(Ψ v ∗ F) ⊢ fupd S d E E (X' (E, ctx (ofVal v), Φ)))
    (hXf : ∀ e', fupd S d E E (X' (E, e', Φ)) ⊢ X' (E, e', Φ)) :
    pwp S d J X E e Ψ ∗ F ⊢ pwp S d J X' E (ctx e) Φ := by
  refine Entails.trans ?_ (pwp_coind (Y := fun a => iprop(∃ e,
    ⌜a = (E, ctx e, Φ) ∧ toVal e = none⌝ ∗ pwp S d J X E e Ψ ∗ F)) ?_)
  · iintro ⟨Hwp, HF⟩
    iexists e
    isplitr
    · ipureintro; exact ⟨rfl, he⟩
    isplitl [Hwp]
    · iexact Hwp
    · iexact HF
  -- A value in the context: its postcondition gives `X'` after a masked update.
  have hvalue : ∀ v : Val, iprop(pwp S d J X E (ofVal v : Expr) Ψ ∗ F) ⊢
      fupd S d E E (X' (E, ctx (ofVal v), Φ)) := by
    intro v
    iintro ⟨Hwp, HF⟩
    imod pwp_value_inv $$ Hwp with Hwp
    iapply hval v
    isplitl [Hwp]
    · iexact Hwp
    · iexact HF
  have hforks : ∀ efs : List Expr,
      ([∗list] ef ∈ efs, iprop(X (S, ef, forkPost) ∨ pwp S d J X S ef forkPost)) ⊢
      [∗list] ef ∈ efs, iprop(X' (S, ef, forkPost) ∨
        ((∃ e, ⌜(S, ef, (forkPost : Val → PROP)) = (E, ctx e, Φ) ∧ toVal e = none⌝ ∗
          pwp S d J X E e Ψ ∗ F) ∨ pwp S d J X' S ef forkPost)) := fun _ =>
    bigSepL_mono fun _ => or_mono (hXX _) ((pwp_mono_hyp hXX).trans or_intro_r)
  rintro ⟨E', e', Φ'⟩
  iintro ⟨%e, %ha, Hwp, HF⟩
  obtain ⟨ha, he⟩ := ha
  cases ha
  rw [wpStep_eq]
  icases pwp_unfold.1 $$ Hwp with Hwp
  imod Hwp
  imodintro
  icases Hwp with (Hwp | HJ)
  · ileft
    rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill he), wpPre_of_toVal_none he]
    iintro %σ HSI
    imod Hwp $$ HSI with ⟨%hred, Hwp⟩
    imodintro
    isplitr
    · ipureintro; exact Context.reducible_fill ctx hred
    iintro %obs %e₂' %σ₂ %efs %hstep
    obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv he hstep
    imod Hwp $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, Hwp, Hefs⟩
    ihave Hefs := hforks efs $$ Hefs
    icases Hwp with (HX | Hwp)
    · imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [HX HF]
      · ileft
        iapply hX
        isplitl [HX]
        · iexact HX
        · iexact HF
      · iexact Hefs
    · cases h₂ : toVal e₂ with
      | none =>
        imodintro
        isplitl [HSI]
        · iexact HSI
        isplitl [Hwp HF]
        · iright
          ileft
          iexists e₂
          isplitr
          · ipureintro; exact ⟨rfl, h₂⟩
          isplitl [Hwp]
          · iexact Hwp
          · iexact HF
        · iexact Hefs
      | some v =>
        obtain rfl := coe_of_toVal_eq_some h₂
        imod hvalue v $$ [Hwp HF] with HX
        · isplitl [Hwp]
          · iexact Hwp
          · iexact HF
        imodintro
        isplitl [HSI]
        · iexact HSI
        isplitl [HX]
        · ileft
          iexact HX
        · iexact Hefs
  · iright
    have hW : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗
          (X (E, e', Ψ) ∨ pwp S d J X E e' Ψ) ∗ F) ∨
          (X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) ⊢
        iprop(X' a ∨ ((∃ e, ⌜a = (E, ctx e, Φ) ∧ toVal e = none⌝ ∗ pwp S d J X E e Ψ ∗ F) ∨
          pwp S d J X' a.1 a.2.1 a.2.2)) := by
      intro a
      refine or_elim ?_ (or_mono (hXX a) ((pwp_mono_hyp hXX).trans or_intro_r))
      iintro ⟨%e', %ha, Hwp, HF⟩
      subst ha
      icases Hwp with (HX | Hwp)
      · ileft
        iapply hX
        isplitl [HX]
        · iexact HX
        · iexact HF
      · cases h₂ : toVal e' with
        | none =>
          iright
          ileft
          iexists e'
          isplitr
          · ipureintro; exact ⟨rfl, h₂⟩
          isplitl [Hwp]
          · iexact Hwp
          · iexact HF
        | some v =>
          obtain rfl := coe_of_toVal_eq_some h₂
          ileft
          iapply hXf
          iapply hvalue v
          isplitl [Hwp]
          · iexact Hwp
          · iexact HF
    iapply J.mono hW
    iapply iface_ctx_frame (J := J) ctx
      (W := fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (Ψ := Ψ) (F := F)
    isplitl [HJ]
    · iexact HJ
    · iexact HF

end bindFrame

section linking

variable {J' : Iface PROP Nm Expr Val} {T : NSet Nm} {R : PROP} {E : NSet Nm} {e : Expr}
  {Φ Ψ : Val → PROP}

/-- The operator of the linked family (`linked`), on the family `Z` at which the continuations of
the implementation may stop. -/
def linkedPre (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val) (T : NSet Nm)
    (R : PROP) (J' : Iface PROP Nm Expr Val) (Z : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP := fun a =>
  fupd (NSet.union S T) d a.1 a.1 iprop((⌜NSet.Subset T a.1⌝ ∗ R ∗ pwp S d J ⊥ a.1 a.2.1 a.2.2) ∨
    ∃ (ctx : Expr → Expr) (e₀ : Expr) (Ψ : Val → PROP),
      ⌜Context ctx ∧ (∀ v : Val, toVal (ctx (ofVal v)) = none) ∧ NSet.Subset T a.1 ∧
        a.2.1 = ctx e₀⌝ ∗
      R ∗ pwp S d J ⊥ a.1 e₀ Ψ ∗
        ∀ v, Ψ v -∗ pwp (NSet.union S T) d J' Z a.1 (ctx (ofVal v)) a.2.2)

/-- The linked family, the coinduction hypothesis of linking (`pwp_link`): client code in the
world linked with the names `T` and the handles `R`. The mask of a configuration contains `T`,
and the client code runs at that mask. After a masked update over `S ∪ T`, a configuration is
client code against `J` over `S` with the handles, or client code `e₀` against `J` over `S` with
the handles under an evaluation context `ctx` of the implementation that is not a value at any
value, with a continuation for the values that `e₀` returns: a weakest precondition of the
implementation over `S ∪ T` against the residual interface `J'` whose coinduction hypothesis is
this family again. It is the greatest fixed point of `linkedPre`. -/
def linked (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val) (T : NSet Nm)
    (R : PROP) (J' : Iface PROP Nm Expr Val) : NSet Nm × Expr × (Val → PROP) → PROP :=
  gfp (linkedPre S d J T R J')

omit [BIAffine PROP] in
/-- The operator of the linked family, at a configuration. -/
theorem linkedPre_eq {Z : NSet Nm × Expr × (Val → PROP) → PROP} :
    linkedPre S d J T R J' Z (E, e, Φ) = fupd (NSet.union S T) d E E
      iprop((⌜NSet.Subset T E⌝ ∗ R ∗ pwp S d J ⊥ E e Φ) ∨
        ∃ (ctx : Expr → Expr) (e₀ : Expr) (Ψ : Val → PROP),
          ⌜Context ctx ∧ (∀ v : Val, toVal (ctx (ofVal v)) = none) ∧ NSet.Subset T E ∧
            e = ctx e₀⌝ ∗
          R ∗ pwp S d J ⊥ E e₀ Ψ ∗
            ∀ v, Ψ v -∗ pwp (NSet.union S T) d J' Z E (ctx (ofVal v)) Φ) :=
  rfl

omit [BIAffine PROP] in
/-- The operator of the linked family is monotone. -/
theorem linkedPre_mono : Mono (linkedPre S d J T R J') := fun _ _ h _ =>
  fupd_mono (or_mono .rfl (exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    sep_mono_right (sep_mono_right (sep_mono_right
      (forall_mono fun _ => wand_mono_right (pwp_mono_hyp h))))))

omit [BIAffine PROP] in
/-- The linked family unfolds to one application of its operator. -/
theorem linked_unfold (a : NSet Nm × Expr × (Val → PROP)) :
    linked S d J T R J' a ⊣⊢ linkedPre S d J T R J' (linked S d J T R J') a :=
  gfp_unfold linkedPre_mono a

omit [BIAffine PROP] in
/-- A configuration of the linked family, unfolded. -/
theorem linked_elim :
    linked S d J T R J' (E, e, Φ) ⊢ fupd (NSet.union S T) d E E
      iprop((⌜NSet.Subset T E⌝ ∗ R ∗ pwp S d J ⊥ E e Φ) ∨
        ∃ (ctx : Expr → Expr) (e₀ : Expr) (Ψ : Val → PROP),
          ⌜Context ctx ∧ (∀ v : Val, toVal (ctx (ofVal v)) = none) ∧ NSet.Subset T E ∧
            e = ctx e₀⌝ ∗
          R ∗ pwp S d J ⊥ E e₀ Ψ ∗
            ∀ v, Ψ v -∗ pwp (NSet.union S T) d J' (linked S d J T R J') E (ctx (ofVal v)) Φ) :=
  (linked_unfold _).1

omit [BIAffine PROP] in
/-- The handles and client code against `J` over `S`, at a mask `E` that contains `T`, are in the
linked family at the mask `E`. -/
theorem linked_intro (hE : NSet.Subset T E) :
    R ∗ pwp S d J ⊥ E e Φ ⊢ linked S d J T R J' (E, e, Φ) := by
  refine Entails.trans ?_ (linked_unfold _).2
  rw [linkedPre_eq]
  iintro ⟨HR, Hwp⟩
  imodintro
  ileft
  isplitr
  · ipureintro; exact hE
  isplitl [HR]
  · iexact HR
  · iexact Hwp

omit [BIAffine PROP] in
/-- Running client code under an evaluation context of the implementation: the handles, the
weakest precondition of the client code `e₀` against `J` over `S` at a mask `E` that contains
`T`, and a continuation of the implementation for the values it returns give a configuration of
the linked family at `ctx e₀`, for a context `ctx` that is not a value at any value. -/
theorem linked_intro_ctx (ctx : Expr → Expr) [hctx : Context ctx]
    (hv : ∀ v : Val, toVal (ctx (ofVal v)) = none) (hE : NSet.Subset T E) {e₀ : Expr} :
    R ∗ pwp S d J ⊥ E e₀ Ψ ∗
      (∀ v, Ψ v -∗ pwp (NSet.union S T) d J' (linked S d J T R J') E (ctx (ofVal v)) Φ) ⊢
      linked S d J T R J' (E, ctx e₀, Φ) := by
  refine Entails.trans ?_ (linked_unfold _).2
  rw [linkedPre_eq]
  iintro ⟨HR, Hwp, HK⟩
  imodintro
  iright
  iexists ctx, e₀, Ψ
  isplitr
  · ipureintro; exact ⟨hctx, hv, hE, rfl⟩
  isplitl [HR]
  · iexact HR
  isplitl [Hwp]
  · iexact Hwp
  · iexact HK

omit [BIAffine PROP] in
/-- The linked family absorbs masked updates at the mask of the configuration. -/
theorem fupd_linked {a : NSet Nm × Expr × (Val → PROP)} :
    fupd (NSet.union S T) d a.1 a.1 (linked S d J T R J' a) ⊢ linked S d J T R J' a :=
  (fupd_mono (linked_unfold a).1).trans (fupd_trans.trans (linked_unfold a).2)

omit [BIAffine PROP] in
/-- The linked family is monotone in the client interface: the client code that it holds is
against a larger interface (coinduction on the greatest fixed point). -/
theorem linked_mono_iface {J₂ : Iface PROP Nm Expr Val} (h : J ≤ J₂)
    {a : NSet Nm × Expr × (Val → PROP)} :
    linked S d J T R J' a ⊢ linked S d J₂ T R J' a :=
  gfp_coind (X := linked S d J T R J') (fun a => (linked_unfold a).1.trans
    (fupd_mono (or_mono (sep_mono_right (sep_mono_right (pwp_mono_iface h)))
      (exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
        sep_mono_right (sep_mono_right (sep_mono_left (pwp_mono_iface h))))))) a

omit [BIAffine PROP] in
/-- The linked family is monotone in the residual interface: the continuations of the
implementation that it holds are against a larger interface (coinduction on the greatest fixed
point). -/
theorem linked_mono_residual {J'' : Iface PROP Nm Expr Val} (h : J' ≤ J'')
    {a : NSet Nm × Expr × (Val → PROP)} :
    linked S d J T R J' a ⊢ linked S d J T R J'' a :=
  gfp_coind (X := linked S d J T R J') (fun a => (linked_unfold a).1.trans
    (fupd_mono (or_mono .rfl (exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
      sep_mono_right (sep_mono_right (sep_mono_right
        (forall_mono fun _ => wand_mono_right (pwp_mono_iface h)))))))) a

omit [BIAffine PROP] in
/-- The linked family is monotone in the handles: the handles that each of its configurations
holds are weakened (coinduction on the greatest fixed point; the continuations of the
implementation are at the family itself, so the candidate covers them). -/
theorem linked_mono_handle {R' : PROP} (h : R ⊢ R') {a : NSet Nm × Expr × (Val → PROP)} :
    linked S d J T R J' a ⊢ linked S d J T R' J' a :=
  gfp_coind (X := linked S d J T R J') (fun a => (linked_unfold a).1.trans
    (fupd_mono (or_mono (sep_mono_right (sep_mono_left h))
      (exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
        sep_mono_right (sep_mono_left h))))) a

/-- The linked family is closed under an evaluation context `ctx` of the implementation that is
not a value at any value, with a continuation of the implementation for the values returned
under it. -/
theorem linked_ctx [J'.Composable] (ctx : Expr → Expr) [hctx : Context ctx]
    (hv : ∀ v : Val, toVal (ctx (ofVal v)) = none) :
    linked S d J T R J' (E, e, Ψ) ∗
      (∀ v, Ψ v -∗ pwp (NSet.union S T) d J' (linked S d J T R J') E (ctx (ofVal v)) Φ) ⊢
      linked S d J T R J' (E, ctx e, Φ) := by
  -- The candidate: the family, and its configurations put under `ctx` with the continuation.
  have hC : ∀ a, iprop(linked S d J T R J' a ∨ ∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗
      linked S d J T R J' (E, e', Ψ) ∗
      (∀ v, Ψ v -∗ pwp (NSet.union S T) d J' (linked S d J T R J') E (ctx (ofVal v)) Φ)) ⊢
      linkedPre S d J T R J' (fun a => iprop(linked S d J T R J' a ∨ ∃ e',
        ⌜a = (E, ctx e', Φ)⌝ ∗ linked S d J T R J' (E, e', Ψ) ∗
        (∀ v, Ψ v -∗ pwp (NSet.union S T) d J' (linked S d J T R J') E
          (ctx (ofVal v)) Φ))) a := by
    intro a
    refine or_elim ((linked_unfold a).1.trans (linkedPre_mono (fun _ => or_intro_l) a)) ?_
    iintro ⟨%e', %ha, HL, HK⟩
    subst ha
    rw [linkedPre_eq]
    icases linked_elim $$ HL with HL
    imod HL
    imodintro
    icases HL with (⟨%hE, HR, Hwp⟩ | ⟨%ctx₁, %e₀, %Ψ₀, %h, HR, Hwp, Hcont⟩)
    · iright
      iexists ctx, e', Ψ
      isplitr
      · ipureintro; exact ⟨hctx, hv, hE, rfl⟩
      isplitl [HR]
      · iexact HR
      isplitl [Hwp]
      · iexact Hwp
      · iintro %v HΨ
        iapply pwp_mono_hyp (fun _ => or_intro_l)
        iapply HK $$ %v HΨ
    · obtain ⟨hctx₁, hv₁, hE, rfl⟩ := h
      iright
      iexists (fun x => ctx (ctx₁ x)), e₀, Ψ₀
      isplitr
      · ipureintro
        exact ⟨context_comp hctx hctx₁, fun v => hctx.toVal_eq_none_fill (hv₁ v), hE, rfl⟩
      isplitl [HR]
      · iexact HR
      isplitl [Hwp]
      · iexact Hwp
      · iintro %w HΨ
        ihave H := Hcont $$ %w HΨ
        iapply pwp_bind_frame (J := J') ctx (fun _ => or_intro_l) (Ψ := Ψ)
          (F := iprop(∀ v, Ψ v -∗ pwp (NSet.union S T) d J' (linked S d J T R J') E
            (ctx (ofVal v)) Φ))
        · intro e''
          iintro ⟨HL, HK⟩
          iright
          iexists e''
          isplitr
          · ipureintro; rfl
          isplitl [HL]
          · iexact HL
          · iexact HK
        · intro v
          iintro ⟨HΨ, HK⟩
          iapply pwp_mono_hyp (fun _ => or_intro_l)
          iapply HK $$ %v HΨ
        isplitl [H]
        · iexact H
        · iexact HK
  refine Entails.trans ?_ (gfp_coind hC (E, ctx e, Φ))
  iintro ⟨HL, HK⟩
  iright
  iexists e
  isplitr
  · ipureintro; rfl
  isplitl [HL]
  · iexact HL
  · iexact HK

omit [BIUpdate PROP] in
/-- A persistent proposition distributes over a big separating conjunction. -/
theorem sep_bigSepL_of_persistent [Persistent R] {A : Type _} {l : List A} {Ψ : A → PROP} :
    R ∗ ([∗list] x ∈ l, Ψ x) ⊢ [∗list] x ∈ l, iprop(R ∗ Ψ x) :=
  (sep_mono_left (intuitionistically_of_intuitionistic.2.trans
    (bigSepL_intro fun _ _ _ => intuitionistically_elim))).trans bigSepL_sep_eqv.2

/-- A persistent proposition enters the continuations of a step of the program: the reduct and
every forked thread receive it. -/
theorem wpPre_sep_persistent [Persistent R] {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    R ∗ wpPre S d W (E, e, Φ) ⊢ wpPre S d (fun a => iprop(R ∗ W a)) (E, e, Φ) := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact sep_elim_right
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h]
    iintro ⟨#HR, H⟩ %σ HSI
    ihave H := H $$ HSI
    imod H with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    ihave H := H $$ %obs %e₂ %σ₂ %efs %hstep
    imod H with ⟨HSI, H, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H]
    · isplitr
      · iexact HR
      · iexact H
    · iapply sep_bigSepL_of_persistent
      isplitr
      · iexact HR
      · iexact Hefs

/-- The step case of linking: a step of the program over `S` into weakest preconditions against
the composable interface `J`, with the handles, is a weakest precondition over `S ∪ T`, against
any interface, with the linked family as its hypothesis, at the same mask `E`, which contains
`T`. The reduct and every forked thread receive the handles; forked threads go from the mask `S`
to the mask `S ∪ T` (`pwp_mask_mono`). -/
theorem wpPre_linked [J.Composable] [Persistent R] (hE : NSet.Subset T E) :
    R ∗ wpPre S d (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
      pwp (NSet.union S T) d J' (linked S d J T R J') E e Φ :=
  wpPre_sep_persistent.trans <| (wpPre_mono_world
    (fun _ _ _ => fupd_mono_domain (NSet.subset_union_left S T)) (NSet.Subset.refl E)
    (fun _ _ => linked_intro hE)
    (fun _ _ => (sep_mono_right (pwp_mask_mono (NSet.subset_union_left S T))).trans
      (linked_intro (NSet.subset_union_right S T)))).trans wpPre_pwp_coind

/-- Client code at a mask `E` that contains `T`, with the handles, is implementation code with
the linked family as its hypothesis, at the same mask, provided every operation of `J` is
implemented with that hypothesis (`hlink`). -/
theorem pwp_linked_of_link [J.Composable] [Persistent R]
    (hlink : ∀ E e Φ, NSet.Subset T E →
      R ∗ J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union S T) d J' (linked S d J T R J') E e Φ)
    (hE : NSet.Subset T E) :
    R ∗ pwp S d J ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' (linked S d J T R J') E e Φ :=
  (sep_mono_right ((pwp_unfold_bot.1.trans (BiEntails.of_eq wpStep_eq).1).trans
    (fupd_mono_domain (NSet.subset_union_left S T)))).trans <|
    fupd_frame_left.trans <| (fupd_mono <| sep_or_left.1.trans <|
      or_elim (wpPre_linked hE) (hlink E e Φ hE)).trans fupd_pwp

/-- **Linking.** A weakest precondition against the composable interface `J` over `S`, with the
persistent handles `R` of the invariants named in `T`, at a mask `E` that contains `T`, is a
weakest precondition against the composable residual interface `J'` over `S ∪ T` at the same
mask, provided every operation of `J` at a mask that contains `T` is implemented over `S ∪ T`
at that mask by a weakest precondition against `J'` whose coinduction hypothesis is the linked
family (`hlink`). No condition relates `S` and `T`. The implementation may open the invariants
named in `T`, for instance to store a continuation in `W` and to resume a stored one; it may run
client code in tail position (`linked_intro`), or under an evaluation context of its own with a
continuation (`linked_intro_ctx`), and that continuation may run client code again in the same
way. With `J' = ∅` the result is a closed program. -/
theorem pwp_link [J.Composable] [J'.Composable] [Persistent R]
    (hlink : ∀ E e Φ, NSet.Subset T E →
      R ∗ J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union S T) d J' (linked S d J T R J') E e Φ)
    (hE : NSet.Subset T E) :
    R ∗ pwp S d J ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ E e Φ := by
  refine (linked_intro (J' := J') hE).trans (pwp_pcoind ?_)
  rintro ⟨E', e', Φ'⟩
  refine linked_elim.trans ((fupd_mono (or_elim ?_ ?_)).trans fupd_pwp)
  · iintro ⟨%hE', H⟩
    iapply pwp_linked_of_link hlink hE'
    iexact H
  · iintro ⟨%ctx, %e₀, %Ψ, %h, HR, Hwp, HK⟩
    obtain ⟨hctx, hv, hE', rfl⟩ := h
    iapply pwp_bind_frame (J := J') ctx (fun _ => .rfl) (Ψ := Ψ)
      (F := iprop(∀ v, Ψ v -∗ pwp (NSet.union S T) d J' (linked S d J T R J') E'
        (ctx (ofVal v)) Φ'))
    · intro e''
      exact linked_ctx ctx hv
    · intro v
      iintro ⟨HΨ, HK⟩
      iapply HK $$ %v HΨ
    isplitl [HR Hwp]
    · iapply pwp_linked_of_link hlink hE'
      isplitl [HR]
      · iexact HR
      · iexact Hwp
    · iexact HK

/-- `pwp_link` for a client at any mask `E`: the result is at the mask `E ∪ T`, to which the
client's weakest precondition is raised first (`pwp_mask_mono`). -/
theorem pwp_link_mask_union [J.Composable] [J'.Composable] [Persistent R]
    (hlink : ∀ E e Φ, NSet.Subset T E →
      R ∗ J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union S T) d J' (linked S d J T R J') E e Φ) :
    R ∗ pwp S d J ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  (sep_mono_right (pwp_mask_mono (NSet.subset_union_left E T))).trans
    (pwp_link hlink (NSet.subset_union_right E T))

/-- The linked family is closed under an evaluation context `ctx` of the client, for a
composable client interface: a configuration whose postcondition is the client's weakest
precondition of `ctx` at the returned value is one at `ctx e`. -/
theorem linked_bind_client [J.Composable] [J'.Composable] [Persistent R]
    (ctx : Expr → Expr) [hctx : Context ctx] :
    linked S d J T R J' (E, e, fun v => pwp S d J ⊥ E (ctx (ofVal v)) Φ) ⊢
      linked S d J T R J' (E, ctx e, Φ) := by
  -- The candidate: the family, and its configurations with the postcondition of the client's
  -- context put under that context, after a masked update.
  have hXX : ∀ a, linked S d J T R J' a ⊢
      fupd (NSet.union S T) d a.1 a.1 iprop(linked S d J T R J' a ∨ ∃ e',
        ⌜a = (E, ctx e', Φ)⌝ ∗ linked S d J T R J'
          (E, e', fun v => pwp S d J ⊥ E (ctx (ofVal v)) Φ)) :=
    fun _ => or_intro_l.trans fupd_intro
  have hC : ∀ a, fupd (NSet.union S T) d a.1 a.1 iprop(linked S d J T R J' a ∨ ∃ e',
        ⌜a = (E, ctx e', Φ)⌝ ∗ linked S d J T R J'
          (E, e', fun v => pwp S d J ⊥ E (ctx (ofVal v)) Φ)) ⊢
      linkedPre S d J T R J' (fun a => fupd (NSet.union S T) d a.1 a.1
        iprop(linked S d J T R J' a ∨ ∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗
          linked S d J T R J'
            (E, e', fun v => pwp S d J ⊥ E (ctx (ofVal v)) Φ))) a := by
    intro a
    refine (fupd_mono (or_elim ((linked_unfold a).1.trans (linkedPre_mono hXX a)) ?_)).trans
      fupd_trans
    iintro ⟨%e', %ha, HL⟩
    subst ha
    rw [linkedPre_eq]
    icases linked_elim $$ HL with HL
    imod HL
    imodintro
    icases HL with (⟨%hE, HR, Hwp⟩ | ⟨%ctx₁, %e₀, %Ψ₀, %h, #HR, Hwp, Hcont⟩)
    · ileft
      isplitr
      · ipureintro; exact hE
      isplitl [HR]
      · iexact HR
      · iapply pwp_bind (J := J) ctx
        iexact Hwp
    · obtain ⟨hctx₁, hv₁, hE, rfl⟩ := h
      iright
      iexists (fun x => ctx (ctx₁ x)), e₀, Ψ₀
      isplitr
      · ipureintro
        exact ⟨context_comp hctx hctx₁, fun v => hctx.toVal_eq_none_fill (hv₁ v), hE, rfl⟩
      isplitl []
      · iexact HR
      isplitl [Hwp]
      · iexact Hwp
      · iintro %w HΨ
        ihave H := Hcont $$ %w HΨ
        iapply pwp_bind_pwp_frame (J := J') ctx (hv₁ w) hXX (F := R)
          (Ψ := fun v => pwp S d J ⊥ E (ctx (ofVal v)) Φ)
        · intro e''
          refine sep_elim_left.trans (Entails.trans ?_ fupd_intro)
          iintro HL
          iright
          iexists e''
          isplitr
          · ipureintro; rfl
          · iexact HL
        · intro v
          exact (sep_comm.1.trans (linked_intro hE)).trans ((hXX _).trans fupd_intro)
        · intro e''
          exact fupd_trans
        isplitl [H]
        · iexact H
        · iexact HR
  refine Entails.trans ?_ (gfp_coind hC (E, ctx e, Φ))
  iintro HL
  imodintro
  iright
  iexists e
  isplitr
  · ipureintro; rfl
  · iexact HL

/-- **Linking a call specification**: a weakest precondition against the interface of the call
specification `C` over `S`, with the persistent handles `R` of the invariants named in `T`, at a
mask `E` that contains `T`, is a weakest precondition against a composable residual interface
`J'` over `S ∪ T` at the same mask, provided every call at a mask that contains `T` satisfies its
specification over `S ∪ T` at that mask, for an arbitrary postcondition `Q`, as a weakest
precondition whose coinduction hypothesis is the linked family (`hcall`). The evaluation context
of the call does not appear: the implementation may continue as a callback that the
specification holds, in tail position (`linked_intro`) or under an evaluation context of its own
(`linked_intro_ctx`), and continue afterwards. -/
theorem CallSpec.pwp_link_call {C : CallSpec PROP Nm Expr Val} [J'.Composable] [Persistent R]
    (hcall : ∀ E e Q, NSet.Subset T E →
      R ∗ C.spec (fun a => pwp S d C.iface ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        pwp (NSet.union S T) d J' (linked S d C.iface T R J') E e Q)
    (hE : NSet.Subset T E) :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ E e Φ := by
  refine pwp_link (fun E e Φ hE => ?_) hE
  rw [CallSpec.iface_eq]
  iintro ⟨#HR, %ctx, %e₁, %h, H⟩
  obtain ⟨hctx, rfl⟩ := h
  icases persistent_entails_right (C.not_value _ _ _ _) $$ H with ⟨%hnv, H⟩
  iapply pwp_bind_pwp_frame (J := J') ctx hnv (fun _ => .rfl) (F := R)
    (X := linked S d C.iface T R J') (Ψ := fun v => pwp S d C.iface ⊥ E (ctx (ofVal v)) Φ)
  · intro e'
    exact sep_elim_left.trans (linked_bind_client ctx)
  · intro v
    exact (sep_comm.1.trans (linked_intro hE)).trans fupd_intro
  · intro e'
    exact fupd_linked (a := (E, e', Φ))
  isplitl [H]
  · iapply hcall E e₁ _ hE
    isplitr
    · iexact HR
    · iexact H
  · iexact HR

/-- `CallSpec.pwp_link_call` for a client at any mask `E`: the result is at the mask `E ∪ T`. -/
theorem CallSpec.pwp_link_call_mask_union {C : CallSpec PROP Nm Expr Val} [J'.Composable]
    [Persistent R]
    (hcall : ∀ E e Q, NSet.Subset T E →
      R ∗ C.spec (fun a => pwp S d C.iface ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        pwp (NSet.union S T) d J' (linked S d C.iface T R J') E e Q) :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  (sep_mono_right (pwp_mask_mono (NSet.subset_union_left E T))).trans
    (CallSpec.pwp_link_call hcall (NSet.subset_union_right E T))

end linking

/-! ## A change of interface under a persistent proposition

`pwp_mono_iface` changes the interface along a pure containment. A containment may hold only in
the presence of a persistent resource `P` (the token of an instance of a family, which a static
interface asks for at each call): then `P` is carried along the coinduction, into the reduct and
the forked threads of every step of the program (`wpPre_sep_persistent`) and into the
continuations of every operation, which needs the interface to frame `P` (`Iface.PersFrame`). -/

section persFrame

variable {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- Monotonicity in the interface under a persistent proposition: if, given `P`, every operation
of `J` is an operation of `J'` whose continuations receive `P` (`h`), then `P` and a weakest
precondition against `J` give one against `J'`, at the same hypothesis. `P` enters the reduct and
the forked threads of every step of the program (`wpPre_sep_persistent`) and the continuations of
every operation (`h`). The containment of a per-instance interface in a family over tokens, under
the token, is of this form (`pwp_of_instance`, `NoStepIndex/Program/Compose.lean`). -/
theorem pwp_mono_iface_pers {P : PROP} [Persistent P] {J' : Iface PROP Nm Expr Val}
    (h : ∀ W a, P ∗ J W a ⊢ J' (fun a => iprop(P ∗ W a)) a) :
    P ∗ pwp S d J X E e Φ ⊢ pwp S d J' X E e Φ := by
  refine pwp_coind (Y := fun a => iprop(P ∗ pwp S d J X a.1 a.2.1 a.2.2))
    (fun ⟨E, e, Φ⟩ => ?_)
  have hW : ∀ a, iprop(P ∗ (X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) ⊢
      iprop(X a ∨ ((P ∗ pwp S d J X a.1 a.2.1 a.2.2) ∨ pwp S d J' X a.1 a.2.1 a.2.2)) :=
    fun _ => sep_or_left.1.trans (or_mono sep_elim_right or_intro_l)
  refine (sep_mono_right pwp_unfold.1).trans (fupd_frame_left.trans (fupd_mono ?_))
  refine sep_or_left.1.trans (or_mono ?_ ?_)
  · exact wpPre_sep_persistent.trans (wpPre_mono hW _)
  · exact (h _ _).trans (J'.mono hW _)

end persFrame

/-! ## The interface as a base hypothesis -/

section base

variable {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- The weakest precondition with a *base hypothesis* `r`, a family at which a proof may stop:
the greatest fixed point of the program-step functional with the disjunct `r`. -/
def bwp (S : NSet Nm) (d : K → PROP) (r : NSet Nm × Expr × (Val → PROP) → PROP)
    (E : NSet Nm) (e : Expr) (Φ : Val → PROP) : PROP :=
  pwp S d (Iface.const r) ⊥ E e Φ

omit [BIAffine PROP] in
/-- The interface as a base hypothesis: `pwp` at the empty hypothesis is the greatest fixed
point, in the family `W` of the continuations of the operations, of the weakest precondition
with the base hypothesis `J W`. -/
theorem pwp_iff_gfp_bwp :
    pwp S d J ⊥ E e Φ ⊣⊢ gfp (fun W a => bwp S d (J W) a.1 a.2.1 a.2.2) (E, e, Φ) := by
  have h := gfp_gfp_diag
    (G := fun V W => wpStep (Expr := Expr) S d (Iface.const (J W)) fun a => iprop(⊥ a ∨ V a))
    (fun {V V' W W'} hV hW a => by
      obtain ⟨E, e, Φ⟩ := a
      exact fupd_mono (or_mono (wpPre_mono (fun a => or_mono .rfl (hV a)) _) (J.mono hW _)))
    (E, e, Φ)
  have hdiag : Mono (fun X => wpStep (Expr := Expr) S d (Iface.const (J X))
      fun a => iprop(⊥ a ∨ X a)) := fun _ _ h ⟨_, _, _⟩ =>
    fupd_mono (or_mono (wpPre_mono (fun a => or_mono .rfl (h a)) _) (J.mono h _))
  have e1 : pwp S d J ⊥ E e Φ ⊣⊢ gfp (fun X => wpStep (Expr := Expr) S d (Iface.const (J X))
      fun a => iprop(⊥ a ∨ X a)) (E, e, Φ) :=
    ⟨gfp_mono pwpStep_mono (fun _ ⟨_, _, _⟩ =>
        fupd_mono (or_mono .rfl (J.mono (fun _ => or_elim false_elim .rfl) _))) _,
      gfp_mono hdiag (fun _ ⟨_, _, _⟩ =>
        fupd_mono (or_mono .rfl (J.mono (fun _ => or_intro_r) _))) _⟩
  exact ⟨e1.1.trans h.2, h.1.trans e1.2⟩

end base

end NoStepIndex
