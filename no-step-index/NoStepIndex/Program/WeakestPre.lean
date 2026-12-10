import NoStepIndex.Program.Core
import NoStepIndex.Fixpoint.Simulation
import NoStepIndex.Fixpoint.LatticeBIFix

/-! # Weakest preconditions

The weakest precondition of this development is `gwp S d J r g E e Φ`: over the invariant domain
`S` at the decoder `d`, against the interface `J`, with the coinduction hypotheses `r`, usable at
once, and `g`, usable after a step, at the mask `E`, of the expression `e` with the
postcondition `Φ`. It is generalized parameterized coinduction (`Lattice.gpaco`,
`NoStepIndex/Fixpoint/GPaco.lean`) of the step functional `wpStep S d J` up to the closure
`wpClo S d`, with no step index and no later. The weakest precondition with the coinduction
hypothesis `X` is `pwp S d J X = gwp S d J ⊥ X`, and a plain specification is at the empty
hypothesis `⊥` (`noHyp`): `pwp S d J ⊥ E e Φ`. Every rule is stated for `gwp`, and `pwp` is
`gwp`, so the rules apply to both.

## Interfaces

An *interface* (`Iface`) is the specification of the operations that a program uses without
implementing them: the operations of the components it is linked with later, in the sense of
the interface of a module. (In a kernel, the context switch of the scheduler; for the clients
of a task queue, `put`.) Formally `J W a` reads: "the configuration `a` is at an operation of
the interface, the precondition of that operation holds, and the configurations at which the
program continues afterwards are in the family `W`". An interface is monotone in `W`. The empty
interface `∅` has no operation: a program verified against it is closed.

A step of the weakest precondition (`wpStep S d J`) is, after a masked update, either a step of
the program (the step functional `wpPre S d` of `NoStepIndex/Program/Core.lean`) or an operation
of the interface. Since the family of the continuations of an operation is the weakest
precondition itself, a specification may hand a weakest precondition over to the component (a
task for a queue, the continuation of a parked thread for a scheduler) and that weakest
precondition may use the same operation again. This is what cannot be said with a closed weakest
precondition: over a cut of the tower, `pwp S d J ⊥` fits at the rank of the cut for every
composable interface that preserves fitting (`fits_pwp_bot`, in `NoStepIndex/Tower/Cut.lean`),
so it can be stored in an invariant at that rank, although the code calls operations whose
implementation opens that invariant.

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
value has its postcondition (`pwp_value_inv`), and bind holds with a continuation that uses the
guarded hypothesis (`gwp_bind_guarded`). This is what composability is for: the unfolding, the
inversion at a value, guarded bind, and through the unfolding the fitting of the weakest
precondition in the tower (`fits_pwp_bot`). Simulation and linking do not need it. The empty
interface is composable, the union of two composable interfaces is composable, and so is the
interface of a *call specification* (`CallSpec`): a specification of calls in the usual form, a
predicate on the call and its postcondition, closed under evaluation contexts by
`CallSpec.iface` (`CallSpec.pwp_call` is the rule of a call).

## Coinduction

`gwp_base` uses the hypothesis `r`; a step (`gwp_step`, `wpPre_gwp`, `iface_gwp`,
`gwp_lift_step`, `gwp_pure_step`) makes the guarded hypothesis `g` usable. `gwp_cofix` adds a
candidate to the guarded hypothesis while proving the candidate, with a Lean-level hypothesis on
the candidate, so that it can be used under any modality; `gwp_cofix_indexed` is its form for an
indexed family, and `gwp_coind` its form in the proof mode. For the parameterized weakest
precondition: `pwp_pcoind` proves the configurations of a family at the empty hypothesis when
each of them satisfies `pwp` with the family as its hypothesis, `pwp_acc` adds a loop head to the
hypothesis inside such a proof, and `pwp_coind` is coinduction on the step. This is the role of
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
one step from itself (`Lattice.gpaco_bot_sim`, `NoStepIndex/Fixpoint/Simulation.lean`). The
corollaries:

* *joint monotonicity* (`gwp_mono_world`, `pwp_mono_world`): the domain, the decoder, the
  interface and the hypotheses grow at once, with `pwp_mask_mono`, `pwp_mono_domain` and
  `pwp_lift_domain`;
* a change of interface under a persistent proposition `P` (`gwp_mono_iface_pers`,
  `pwp_mono_iface_pers`): when, given `P`, every operation of `J` is one of `J'` whose
  continuations receive `P`, then `P` and a weakest precondition against `J` give one against
  `J'`. This is the bridge from a per-instance interface to a static family over tokens, under
  the token (`pwp_of_instance`, in `NoStepIndex/Program/Compose.lean`);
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
`NoStepIndex/Program/Compose.lean` is stated over it.

## The closed weakest precondition

`cwp` (in `Core.lean`), the greatest fixed point of the program-step functional alone, is an
implementation detail: it is `pwp` against the empty interface at the empty hypothesis
(`pwp_empty`), and adequacy is proved for it. -/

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

/-- An interface is *monotone in the mask* when an operation at a mask is one at every larger
mask, for a family of continuations that is monotone in the mask. It is what `pwp_link` asks of
the client's interface: an operation that the client uses at a mask is implemented at a larger
mask, one that contains the names of the library. The empty interface and unions are monotone in
the mask, and so is every composable interface (`Iface.Composable` extends this class). -/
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

/-! ## One step -/

/-- One step of the weakest precondition against the interface `J`, over the domain `S` at the
decoder `d`: after a masked update with an unchanged mask, either a step of the program (the
step functional `wpPre S d`) into the family `W`, or an operation of the interface whose
continuations are in `W`. -/
def wpStep (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val)
    (W : NSet Nm × Expr × (Val → PROP) → PROP) : NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ))

variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}

section wpStep

variable {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- One step of the weakest precondition, at a configuration. -/
theorem wpStep_eq :
    wpStep S d J W (E, e, Φ) = fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ)) :=
  rfl

omit [BIAffine PROP] in
/-- One step of the weakest precondition, unfolded. -/
theorem wpStep_elim :
    wpStep S d J W (E, e, Φ) ⊢ fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ)) :=
  .rfl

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

end wpStep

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

/-- A *composable* interface: it has no operation at a value; an operation may be used under
any evaluation context `ctx` and with any frame `F` (the continuations of the operation that are
continuations of the calling thread, at the mask and with the postcondition of the caller, may
instead run under `ctx`, with another postcondition, and carry `F`); and it is monotone in the
mask (`Iface.MaskMono`). The last two make the closure of the weakest precondition weakly
compatible with its step (`wpClo_wcompatible`); the first gives the inversion at a value
(`pwp_value_inv`). The empty interface is composable, so is the union of two composable
interfaces, and so is the interface of a call specification (`CallSpec.iface`). -/
class Iface.Composable (J : Iface PROP Nm Expr Val) : Prop extends J.MaskMono where
  /-- No operation at a value. -/
  not_value : ∀ (W : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (v : Val)
    (Φ : Val → PROP), J W (E, ofVal v, Φ) ⊢ False
  /-- An operation under an evaluation context, with a frame. -/
  ctx_frame : ∀ (ctx : Expr → Expr) [Context ctx] (F : PROP)
    (W : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Ψ Φ : Val → PROP),
    J W (E, e, Ψ) ∗ F ⊢
      J (fun a => iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗ W (E, e', Ψ) ∗ F) ∨ W a)) (E, ctx e, Φ)

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The empty interface is composable. -/
instance Iface.composable_empty : (∅ : Iface PROP Nm Expr Val).Composable where
  toMaskMono := Iface.maskMono_empty
  not_value _ _ _ _ := .rfl
  ctx_frame _ _ _ _ _ _ _ _ := wand_elim false_elim

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The union of two composable interfaces is composable. -/
instance Iface.composable_union {J₁ J₂ : Iface PROP Nm Expr Val} [h₁ : J₁.Composable]
    [h₂ : J₂.Composable] : (J₁ ∪ J₂).Composable where
  toMaskMono := Iface.maskMono_union
  not_value W E v Φ := or_elim (h₁.not_value W E v Φ) (h₂.not_value W E v Φ)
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
/-- An operation of a composable interface with a frame on its postcondition (`iface_ctx_frame`
with the empty context). -/
theorem iface_post_frame {F : PROP} {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    J W (E, e, Ψ) ∗ F ⊢
      J (fun a => iprop((∃ e', ⌜a = (E, e', Φ)⌝ ∗ W (E, e', Ψ) ∗ F) ∨ W a)) (E, e, Φ) :=
  iface_ctx_frame (State := State) (Obs := Obs) (ctx := id)

end composable

/-! ## The closure

The weakest precondition is taken up to three closures on families of configurations: bind
(`bindClo`), the weakening of the mask and of the postcondition (`weakenClo`, the masked update
of the postcondition at the smaller mask), and a masked update in front (`fupdClo`). Their join is
`wpClo S d`. They do not depend on the interface. -/

/-- Bind: a configuration `(E, e, Ψ)` of `W` whose returned values continue in `W` under the
evaluation context `ctx`, with the postcondition `Φ`, gives the configuration `(E, ctx e, Φ)`. -/
def bindClo (W : NSet Nm × Expr × (Val → PROP) → PROP) : NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e', Φ) => iprop(∃ (ctx : Expr → Expr) (e : Expr) (Ψ : Val → PROP),
      ⌜Context ctx ∧ e' = ctx e⌝ ∗ W (E, e, Ψ) ∗ ∀ v, Ψ v -∗ W (E, ctx (ofVal v), Φ))

/-- Weakening of the mask and of the postcondition: a configuration `(E', e, Ψ)` of `W` at a
smaller mask, whose returned values give `Φ` after a masked update at `E'`, gives the
configuration `(E, e, Φ)`. -/
def weakenClo (S : NSet Nm) (d : K → PROP) (W : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => iprop(∃ (E' : NSet Nm) (Ψ : Val → PROP), ⌜NSet.Subset E' E⌝ ∗ W (E', e, Ψ) ∗
      ∀ v, Ψ v -∗ fupd S d E' E' (Φ v))

/-- A masked update with an unchanged mask in front of a configuration of `W`. -/
def fupdClo (S : NSet Nm) (d : K → PROP) (W : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => fupd S d E E (W (E, e, Φ))

/-- The closure of the weakest precondition: bind, weakening, masked updates. -/
def wpClo (S : NSet Nm) (d : K → PROP) (W : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP := fun a =>
  iprop(bindClo W a ∨ weakenClo S d W a ∨ fupdClo S d W a)

section closure

variable {W : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr}
  {Φ Ψ : Val → PROP}

omit [BIAffine PROP] [BIUpdate PROP] [ProgramG PROP State Val] in
/-- Bind is monotone. -/
theorem bindClo_mono : Mono (bindClo (PROP := PROP) (Nm := Nm) (Expr := Expr) (Val := Val)) := by
  rintro W W' h ⟨E, e', Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    sep_mono_right (sep_mono (h _) (forall_mono fun _ => wand_mono_right (h _)))

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- Weakening is monotone. -/
theorem weakenClo_mono : Mono (weakenClo (Expr := Expr) (Val := Val) S d) := by
  rintro W W' h ⟨E, e, Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (sep_mono_left (h _))

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- A masked update in front is monotone. -/
theorem fupdClo_mono : Mono (fupdClo (Expr := Expr) (Val := Val) S d) := by
  rintro W W' h ⟨E, e, Φ⟩
  exact fupd_mono (h _)

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- The closure is monotone. -/
theorem wpClo_mono : Mono (wpClo (Expr := Expr) (Val := Val) S d) :=
  fun _ _ h a => or_mono (bindClo_mono h a) (or_mono (weakenClo_mono h a) (fupdClo_mono h a))

omit [BIAffine PROP] [BIUpdate PROP] [ProgramG PROP State Val] in
/-- An instance of bind. -/
theorem bindClo_intro (ctx : Expr → Expr) [hctx : Context ctx] :
    W (E, e, Ψ) ∗ (∀ v, Ψ v -∗ W (E, ctx (ofVal v), Φ)) ⊢ bindClo W (E, ctx e, Φ) := by
  dsimp only [bindClo]
  iintro ⟨H, HK⟩
  iexists ctx, e, Ψ
  isplitr
  · ipureintro; exact ⟨hctx, rfl⟩
  isplitl [H]
  · iexact H
  · iexact HK

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- An instance of weakening. -/
theorem weakenClo_intro (hE : NSet.Subset E' E) :
    W (E', e, Ψ) ∗ (∀ v, Ψ v -∗ fupd S d E' E' (Φ v)) ⊢ weakenClo S d W (E, e, Φ) := by
  dsimp only [weakenClo]
  iintro ⟨H, HK⟩
  iexists E', Ψ
  isplitr
  · ipureintro; exact hE
  isplitl [H]
  · iexact H
  · iexact HK

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- Bind is part of the closure. -/
theorem bindClo_wpClo (a : NSet Nm × Expr × (Val → PROP)) : bindClo W a ⊢ wpClo S d W a :=
  or_intro_l

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- Weakening is part of the closure. -/
theorem weakenClo_wpClo (a : NSet Nm × Expr × (Val → PROP)) :
    weakenClo S d W a ⊢ wpClo S d W a :=
  or_intro_l.trans or_intro_r

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- A masked update in front is part of the closure. -/
theorem fupdClo_wpClo (a : NSet Nm × Expr × (Val → PROP)) : fupdClo S d W a ⊢ wpClo S d W a :=
  or_intro_r.trans or_intro_r

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- The closure is monotone in the world: the domain and the decoder may change as long as every
masked update of the first is one of the second. -/
theorem wpClo_mono_world {S' : NSet Nm} {d' : K → PROP}
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (a : NSet Nm × Expr × (Val → PROP)) : wpClo S d W a ⊢ wpClo S' d' W a := by
  obtain ⟨E₀, e₀, Φ₀⟩ := a
  refine or_mono .rfl (or_mono ?_ (hfupd _ _ _))
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (sep_mono_right
    (forall_mono fun _ => wand_mono_right (hfupd _ _ _)))

end closure

/-! ## The weakest precondition -/

/-- The weakest precondition over the domain `S` at the decoder `d`, against the interface `J`,
with the coinduction hypotheses `r`, usable at once, and `g`, usable after a step: generalized
parameterized coinduction (`Lattice.gpaco`) of the step `wpStep S d J` up to the closure
`wpClo S d`. -/
def gwp (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val)
    (r g : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) :
    PROP :=
  Lattice.gpaco (wpStep S d J) (wpClo S d) r g (E, e, Φ)

/-- The weakest precondition with the coinduction hypothesis `X`, usable after a step: `gwp` with
no hypothesis usable at once. At the empty hypothesis `⊥` it is the plain weakest
precondition. -/
abbrev pwp (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val)
    (X : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) :
    PROP :=
  gwp S d J ⊥ X E e Φ

section gupaco

variable {W r g : NSet Nm × Expr × (Val → PROP) → PROP}

omit [BIAffine PROP] in
/-- The step is monotone, in the lattice of families. -/
theorem wpStep_monotone : Lattice.Monotone (wpStep (Expr := Expr) S d J) := wpStep_mono

omit [BIAffine PROP] [ProgramG PROP State Val] in
/-- The closure is monotone, in the lattice of families. -/
theorem wpClo_monotone : Lattice.Monotone (wpClo (Expr := Expr) (Val := Val) S d) := wpClo_mono

omit [BIAffine PROP] in
/-- `gwp`, as a family, is `gpaco`. -/
theorem gwp_eq_gpaco :
    (fun a => gwp S d J r g a.1 a.2.1 a.2.2) = Lattice.gpaco (wpStep S d J) (wpClo S d) r g :=
  rfl

omit [BIAffine PROP] in
/-- A family is below its closure `gupaco`. -/
theorem le_gupaco_apply (a : NSet Nm × Expr × (Val → PROP)) :
    W a ⊢ Lattice.gupaco (wpStep S d J) (wpClo S d) W a :=
  Lattice.pi_le_iff_entails.1 Lattice.gpaco_base a

omit [BIAffine PROP] in
/-- A step into a family is in its closure `gupaco`. -/
theorem wpStep_le_gupaco_apply (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S d J W a ⊢ Lattice.gupaco (wpStep S d J) (wpClo S d) W a :=
  Lattice.pi_le_iff_entails.1
    (Lattice.le_trans (wpStep_monotone Lattice.gpaco_base) (Lattice.gpaco_step wpStep_monotone)) a

omit [BIAffine PROP] in
/-- `gupaco` is closed under the closure. -/
theorem wpClo_gupaco_apply (a : NSet Nm × Expr × (Val → PROP)) :
    wpClo S d (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a ⊢
      Lattice.gupaco (wpStep S d J) (wpClo S d) W a :=
  Lattice.pi_le_iff_entails.1 (Lattice.clo_gpaco_le wpClo_monotone) a

end gupaco

/-! ### Weak compatibility

For a composable interface, the closure commutes with one step up to `gupaco`: bind and weakening
move under the step of the program (by the evaluation context and the mask of the step) and under
an operation (by `Iface.Composable.ctx_frame`, and for weakening `Iface.MaskMono.mask_mono` on
the upward closure in the mask). -/

section compatible

variable [J.Composable] {W : NSet Nm × Expr × (Val → PROP) → PROP}

omit [BIAffine PROP] [J.Composable] in
/-- A masked update in front of one step is one step. -/
theorem fupdClo_wpStep (a : NSet Nm × Expr × (Val → PROP)) :
    fupdClo S d (wpStep S d J W) a ⊢
      wpStep S d J (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a := by
  obtain ⟨E, e, Φ⟩ := a
  refine Entails.trans ?_
    (wpStep_mono (fun a => le_gupaco_apply (S := S) (d := d) (J := J) (W := W) a) (E, e, Φ))
  exact fupd_trans

/-- Bind of one step is one step into bind. -/
theorem bindClo_wpStep (a : NSet Nm × Expr × (Val → PROP)) :
    bindClo (wpStep S d J W) a ⊢
      wpStep S d J (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a := by
  obtain ⟨E, e', Φ⟩ := a
  dsimp only [bindClo]
  rw [wpStep_eq]
  iintro ⟨%ctx, %e, %Ψ, %h, H, HK⟩
  obtain ⟨hctx, rfl⟩ := h
  haveI := hctx
  icases wpStep_elim $$ H with H
  imod H
  icases H with (H | HJ)
  · cases h : toVal e with
    | some v =>
      obtain rfl := coe_of_toVal_eq_some h
      rw [wpPre_of_toVal_some h]
      imod H
      ihave HK := HK $$ %v H
      icases wpStep_elim $$ HK with HK
      imod HK
      imodintro
      iapply or_mono (wpPre_mono (fun a => le_gupaco_apply a) _)
        (J.mono (fun a => le_gupaco_apply a) _)
      iexact HK
    | none =>
      imodintro
      ileft
      rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill h), wpPre_of_toVal_none h]
      iintro %σ HSI
      imod H $$ HSI with ⟨%hred, H⟩
      imodintro
      isplitr
      · ipureintro; exact Context.reducible_fill ctx hred
      iintro %obs %e₂' %σ₂ %efs %hstep
      obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv h hstep
      imod H $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, H, Hefs⟩
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [H HK]
      · iapply wpClo_gupaco_apply
        iapply bindClo_wpClo
        iapply bindClo_intro ctx (Ψ := Ψ)
        isplitl [H]
        · iapply le_gupaco_apply
          iexact H
        · iintro %v HΨ
          iapply wpStep_le_gupaco_apply
          iapply HK
          iexact HΨ
      · iapply bigSepL_mono fun _ => le_gupaco_apply _
        iexact Hefs
  · imodintro
    iright
    have hV : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop((∃ e₁, ⌜a = (E, ctx e₁, Φ)⌝ ∗ W (E, e₁, Ψ) ∗
          ∀ v, Ψ v -∗ wpStep S d J W (E, ctx (ofVal v), Φ)) ∨ W a) ⊢
        Lattice.gupaco (wpStep S d J) (wpClo S d) W a := by
      intro a
      refine or_elim ?_ (le_gupaco_apply a)
      iintro ⟨%e₁, %ha, H, HK⟩
      subst ha
      iapply wpClo_gupaco_apply
      iapply bindClo_wpClo
      iapply bindClo_intro ctx (Ψ := Ψ)
      isplitl [H]
      · iapply le_gupaco_apply
        iexact H
      · iintro %v HΨ
        iapply wpStep_le_gupaco_apply
        iapply HK
        iexact HΨ
    iapply J.mono hV
    iapply iface_ctx_frame (J := J) ctx (W := W) (Ψ := Ψ)
      (F := iprop(∀ v, Ψ v -∗ wpStep S d J W (E, ctx (ofVal v), Φ)))
    isplitl [HJ]
    · iexact HJ
    · iexact HK

/-- Weakening of one step is one step into weakening. -/
theorem weakenClo_wpStep (a : NSet Nm × Expr × (Val → PROP)) :
    weakenClo S d (wpStep S d J W) a ⊢
      wpStep S d J (Lattice.gupaco (wpStep S d J) (wpClo S d) W) a := by
  obtain ⟨E, e, Φ⟩ := a
  dsimp only [weakenClo]
  rw [wpStep_eq]
  iintro ⟨%E', %Ψ, %hE, H, HK⟩
  icases wpStep_elim $$ H with H
  imod fupd_mask_mono hE $$ H with H
  icases H with (H | HJ)
  · cases h : toVal e with
    | some v =>
      obtain rfl := coe_of_toVal_eq_some h
      rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
      imodintro
      ileft
      iapply fupd_mask_mono hE
      imod H
      iapply HK
      iexact H
    | none =>
      imodintro
      ileft
      rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h]
      iintro %σ HSI
      imod fupd_mask_subseteq (S := S) (d := d) hE with Hclose
      imod H $$ HSI with ⟨%hred, H⟩
      imodintro
      isplitr
      · ipureintro; exact hred
      iintro %obs %e₂ %σ₂ %efs %hstep
      imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, H, Hefs⟩
      imod Hclose
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [H HK]
      · iapply wpClo_gupaco_apply
        iapply weakenClo_wpClo
        iapply weakenClo_intro hE (Ψ := Ψ)
        isplitl [H]
        · iapply le_gupaco_apply
          iexact H
        · iexact HK
      · iapply bigSepL_mono fun _ => le_gupaco_apply _
        iexact Hefs
  · imodintro
    iright
    -- The continuations, closed upwards in the mask.
    have hU : ∀ E₀ E₁ e₀ Φ₀, NSet.Subset E₀ E₁ →
        iprop(∃ E₂, ⌜NSet.Subset E₂ E₀⌝ ∗ Lattice.gupaco (wpStep S d J) (wpClo S d) W (E₂, e₀, Φ₀))
          ⊢ iprop(∃ E₂, ⌜NSet.Subset E₂ E₁⌝ ∗
            Lattice.gupaco (wpStep S d J) (wpClo S d) W (E₂, e₀, Φ₀)) := by
      intro E₀ E₁ e₀ Φ₀ h
      iintro ⟨%E₂, %h₂, H⟩
      iexists E₂
      isplitr
      · ipureintro; exact h₂.trans h
      · iexact H
    have hG : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop(∃ E₂, ⌜NSet.Subset E₂ a.1⌝ ∗
          Lattice.gupaco (wpStep S d J) (wpClo S d) W (E₂, a.2.1, a.2.2)) ⊢
        Lattice.gupaco (wpStep S d J) (wpClo S d) W a := by
      rintro ⟨E₁, e₁, Φ₁⟩
      iintro ⟨%E₂, %h₂, H⟩
      iapply wpClo_gupaco_apply
      iapply weakenClo_wpClo
      iapply weakenClo_intro h₂ (Ψ := Φ₁)
      isplitl [H]
      · iexact H
      · iintro %v Hv
        imodintro
        iexact Hv
    have hV : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop((∃ e₁, ⌜a = (E', e₁, Φ)⌝ ∗ W (E', e₁, Ψ) ∗
          ∀ v, Ψ v -∗ fupd S d E' E' (Φ v)) ∨ W a) ⊢
        iprop(∃ E₂, ⌜NSet.Subset E₂ a.1⌝ ∗
          Lattice.gupaco (wpStep S d J) (wpClo S d) W (E₂, a.2.1, a.2.2)) := by
      rintro ⟨E₁, e₁, Φ₁⟩
      refine or_elim ?_ ?_
      · iintro ⟨%e₂, %ha, H, HK⟩
        cases ha
        dsimp only
        iexists E'
        isplitr
        · ipureintro; exact NSet.Subset.refl _
        iapply wpClo_gupaco_apply
        iapply weakenClo_wpClo
        iapply weakenClo_intro (NSet.Subset.refl E') (Ψ := Ψ)
        isplitl [H]
        · iapply le_gupaco_apply
          iexact H
        · iexact HK
      · iintro H
        iexists E₁
        isplitr
        · ipureintro; exact NSet.Subset.refl _
        iapply le_gupaco_apply
        iexact H
    iapply J.mono hG
    iapply iface_mask_mono (J := J) (W := fun a => iprop(∃ E₂, ⌜NSet.Subset E₂ a.1⌝ ∗
      Lattice.gupaco (wpStep S d J) (wpClo S d) W (E₂, a.2.1, a.2.2))) hU hE
    iapply J.mono hV
    iapply iface_post_frame (J := J) (W := W) (Ψ := Ψ) (Φ := Φ)
      (F := iprop(∀ v, Ψ v -∗ fupd S d E' E' (Φ v)))
    isplitl [HJ]
    · iexact HJ
    · iexact HK

/-- **Weak compatibility**: for a composable interface, the closure of the weakest precondition
is weakly compatible with its step. -/
theorem wpClo_wcompatible : Lattice.WCompatible (wpStep S d J) (wpClo S d) :=
  ⟨wpClo_monotone, fun _ a =>
    or_elim (bindClo_wpStep a) (or_elim (weakenClo_wpStep a) (fupdClo_wpStep a))⟩

end compatible

/-! ## Rules at all hypotheses

These hold against every interface and at all hypotheses. -/

section gwp

variable {r g r' g' : NSet Nm × Expr × (Val → PROP) → PROP} {E E' E₁ E₂ : NSet Nm}
  {e e₁ e₂ : Expr} {v : Val} {Φ Ψ : Val → PROP} {R : PROP}

omit [BIAffine PROP] in
/-- The hypothesis usable at once. -/
theorem gwp_base : r (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  Lattice.pi_le_iff_entails.1 Lattice.gpaco_base (E, e, Φ)

omit [BIAffine PROP] in
/-- One step, after which the guarded hypothesis is usable at once. -/
theorem gwp_step :
    wpStep S d J (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_step wpStep_monotone) (E, e, Φ)

omit [BIAffine PROP] in
/-- A step of the program, after which the guarded hypothesis is usable at once. -/
theorem wpPre_gwp :
    wpPre S d (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  wpPre_wpStep.trans gwp_step

omit [BIAffine PROP] in
/-- An operation of the interface, whose continuations may use the guarded hypothesis at
once. -/
theorem iface_gwp :
    J (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  iface_wpStep.trans gwp_step

omit [BIAffine PROP] in
/-- Monotonicity in the hypotheses. -/
theorem gwp_hyp_mono (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a) :
    gwp S d J r g E e Φ ⊢ gwp S d J r' g' E e Φ :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_monotone wpStep_monotone hr hg) (E, e, Φ)

omit [BIAffine PROP] in
/-- The weakest precondition at the guarded hypothesis usable at once is weaker. -/
theorem gwp_of_guard (h : ∀ a, r a ⊢ g a) : gwp S d J r g E e Φ ⊢ gwp S d J g g E e Φ :=
  gwp_hyp_mono h fun _ => .rfl

omit [BIAffine PROP] in
/-- `gwp` is a pre-fixed point of the step: the hypothesis of the laws `wpPre_fp_*` of
`NoStepIndex/Program/Core.lean`. -/
theorem wpStep_gwp_fold (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S d J (fun a => gwp S d J r g a.1 a.2.1 a.2.2) a ⊢ gwp S d J r g a.1 a.2.1 a.2.2 :=
  Lattice.pi_le_iff_entails.1 (Lattice.le_trans
    (wpStep_monotone (Lattice.gpaco_monotone wpStep_monotone Lattice.le_sup_right
      Lattice.le_sup_left)) (Lattice.gpaco_step_gen wpStep_monotone)) a

omit [BIAffine PROP] in
/-- `gwp` is a pre-fixed point of the step functional of the program. -/
theorem wpPre_gwp_fold (a : NSet Nm × Expr × (Val → PROP)) :
    wpPre S d (fun a => gwp S d J r g a.1 a.2.1 a.2.2) a ⊢ gwp S d J r g a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  exact wpPre_wpStep.trans (wpStep_gwp_fold _)

omit [BIAffine PROP] in
/-- A masked update with an unchanged mask is absorbed. -/
theorem fupd_gwp : fupd S d E E (gwp S d J r g E e Φ) ⊢ gwp S d J r g E e Φ :=
  (fupdClo_wpClo (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) (E, e, Φ)).trans <|
    Lattice.pi_le_iff_entails.1 (Lattice.clo_gpaco_le wpClo_monotone) (E, e, Φ)

omit [BIAffine PROP] in
/-- Weakening at a smaller mask: the mask grows, and the postcondition is weakened through a
masked update at the smaller mask. -/
theorem gwp_weaken (hE : NSet.Subset E₁ E₂) :
    gwp S d J r g E₁ e Φ ∗ (∀ v, Φ v -∗ fupd S d E₁ E₁ (Ψ v)) ⊢ gwp S d J r g E₂ e Ψ :=
  (weakenClo_intro (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) hE).trans <|
    (weakenClo_wpClo _).trans <|
      Lattice.pi_le_iff_entails.1 (Lattice.clo_gpaco_le wpClo_monotone) (E₂, e, Ψ)

omit [BIAffine PROP] in
/-- Bind, with the continuation as a frame: an expression in an evaluation context, from the
expression with a postcondition from which the context continues. -/
theorem gwp_bind_wand (ctx : Expr → Expr) [Context ctx] :
    gwp S d J r g E e Ψ ∗ (∀ v, Ψ v -∗ gwp S d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ :=
  (bindClo_intro (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) ctx).trans <|
    (bindClo_wpClo (S := S) (d := d) _).trans <|
      Lattice.pi_le_iff_entails.1 (Lattice.clo_gpaco_le wpClo_monotone) (E, ctx e, Φ)

/-- Bind: the weakest precondition of an expression in an evaluation context, from that of the
expression with the context's weakest precondition as its postcondition. -/
theorem gwp_bind (ctx : Expr → Expr) [Context ctx] :
    gwp S d J r g E e (fun v => gwp S d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ := by
  iintro H
  iapply gwp_bind_wand ctx
  isplitl [H]
  · iexact H
  · iintro %v H
    iexact H

omit [BIAffine PROP] in
/-- A value whose postcondition holds after a masked update. -/
theorem gwp_value_fupd : fupd S d E E (Φ v) ⊢ gwp S d J r g E (ofVal v : Expr) Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).2.trans wpPre_gwp

omit [BIAffine PROP] in
/-- A value whose postcondition holds. -/
theorem gwp_value : Φ v ⊢ gwp S d J r g E (ofVal v : Expr) Φ :=
  fupd_intro.trans gwp_value_fupd

/-- Strong monotonicity: the mask may grow, and the postcondition is weakened through a masked
update at the larger mask. -/
theorem gwp_strong_mono (hE : NSet.Subset E₁ E₂) :
    gwp S d J r g E₁ e Φ ∗ (∀ v, Φ v -∗ fupd S d E₂ E₂ (Ψ v)) ⊢ gwp S d J r g E₂ e Ψ := by
  iintro ⟨H, HK⟩
  iapply gwp_weaken (NSet.Subset.refl E₂)
  isplitl [H]
  · iapply gwp_weaken hE (Ψ := Φ)
    isplitl [H]
    · iexact H
    · iintro %v Hv
      imodintro
      iexact Hv
  · iexact HK

/-- Bind, with a smaller mask for the inner expression. -/
theorem gwp_bind_strong (ctx : Expr → Expr) [Context ctx] (hE : NSet.Subset E' E) :
    gwp S d J r g E' e Ψ ∗ (∀ v, Ψ v -∗ gwp S d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ := by
  iintro ⟨H, HK⟩
  iapply gwp_bind_wand ctx
  isplitl [H]
  · iapply gwp_weaken hE (Ψ := Ψ)
    isplitl [H]
    · iexact H
    · iintro %v Hv
      imodintro
      iexact Hv
  · iexact HK

/-- Monotonicity in the postcondition. -/
theorem gwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : gwp S d J r g E e Φ ⊢ gwp S d J r g E e Ψ := by
  iintro H
  iapply gwp_weaken (NSet.Subset.refl E)
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iapply h
    iexact Hv

/-- The mask may grow. -/
theorem gwp_mask_mono (hE : NSet.Subset E₁ E₂) : gwp S d J r g E₁ e Φ ⊢ gwp S d J r g E₂ e Φ := by
  iintro H
  iapply gwp_weaken hE
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iexact Hv

/-- A masked update in the postcondition is absorbed. -/
theorem gwp_fupd : gwp S d J r g E e (fun v => fupd S d E E (Φ v)) ⊢ gwp S d J r g E e Φ := by
  iintro H
  iapply gwp_weaken (NSet.Subset.refl E)
  isplitl [H]
  · iexact H
  · iintro %v Hv
    iexact Hv

/-- The wand rule. -/
theorem gwp_wand : gwp S d J r g E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ gwp S d J r g E e Ψ := by
  iintro ⟨H, HK⟩
  iapply gwp_weaken (NSet.Subset.refl E)
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iapply HK
    iexact Hv

/-- Framing on the left. -/
theorem gwp_frame_left : R ∗ gwp S d J r g E e Φ ⊢ gwp S d J r g E e fun v => iprop(R ∗ Φ v) := by
  iintro ⟨HR, H⟩
  iapply gwp_wand
  isplitl [H]
  · iexact H
  · iintro %v Hv
    isplitl [HR]
    · iexact HR
    · iexact Hv

/-- Framing on the right. -/
theorem gwp_frame_right : gwp S d J r g E e Φ ∗ R ⊢ gwp S d J r g E e fun v => iprop(Φ v ∗ R) := by
  iintro ⟨H, HR⟩
  iapply gwp_wand
  isplitl [H]
  · iexact H
  · iintro %v Hv
    isplitl [Hv]
    · iexact Hv
    · iexact HR

omit [BIAffine PROP] in
/-- The non-value case of a step of the program, as an introduction rule: the reduct and the
forked threads may use the guarded hypothesis at once. -/
theorem gwp_lift_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ gwp S d J g g E e₂ Φ ∗
          [∗list] ef ∈ efs, gwp S d J g g S ef forkPost))) ⊢ gwp S d J r g E e Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_none h)).2.trans wpPre_gwp


/-- A step into a value, with the masks unchanged; the forked threads may use the guarded
hypothesis at once. -/
theorem gwp_lift_atomic_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E E
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d E E iprop(stateInterp σ₂ ∗ (∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
          [∗list] ef ∈ efs, gwp S d J g g S ef forkPost))) ⊢ gwp S d J r g E e Φ := by
  refine Entails.trans ?_ (gwp_lift_step h)
  iintro H %σ HSI
  imod H $$ HSI with ⟨%hred, H⟩
  imod fupd_mask_subseteq (S := S) (d := d) (NSet.empty_subset E) with Hclose
  imodintro
  isplitr
  · ipureintro; exact hred
  iintro %obs %e₂ %σ₂ %efs %hstep
  imod Hclose
  imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, ⟨%v, %hv, HΦ⟩, Hefs⟩
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitl [HΦ]
  · obtain rfl := coe_of_toVal_eq_some hv
    iapply gwp_value
    iexact HΦ
  · iexact Hefs

/-- A pure, deterministic step that forks no thread, into any family. -/
theorem wpPre_lift_pure_det_step [Inhabited State] {W : NSet Nm × Expr × (Val → PROP) → PROP}
    (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd S d E E (W (E, e₂, Φ)) ⊢ wpPre S d W (E, e₁, Φ) := by
  rw [wpPre_of_toVal_none (toVal_none_of_reducible (hsafe default))]
  iintro H %σ HSI
  imod H
  imod fupd_mask_subseteq (S := S) (d := d) (NSet.empty_subset E) with Hclose
  imodintro
  isplitr
  · ipureintro; exact hsafe σ
  iintro %obs %e₂' %σ₂ %efs %hstep
  obtain ⟨rfl, rfl, rfl⟩ := hdet hstep
  imod Hclose
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitl [H]
  · iexact H
  · iempintro

/-- A pure, deterministic step that forks no thread; the reduct may use the guarded hypothesis
at once. -/
theorem gwp_lift_pure_det_step [Inhabited State] (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd S d E E (gwp S d J g g E e₂ Φ) ⊢ gwp S d J r g E e₁ Φ :=
  (wpPre_lift_pure_det_step hsafe hdet).trans wpPre_gwp

/-- A pure step; the reduct may use the guarded hypothesis at once. -/
theorem gwp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    gwp S d J g g E e₂ Φ ⊢ gwp S d J r g E e₁ Φ :=
  fupd_intro.trans <| gwp_lift_pure_det_step
    (fun σ => reducible_of_reducibleNoObs (hpure.safe σ))
    (fun hstep => by
      obtain ⟨-, h₁, h₂, h₃⟩ := hpure.deterministic hstep
      exact ⟨h₁.symm, h₂.symm, h₃⟩)

/-- A nonempty sequence of pure steps; the reduct may use the guarded hypothesis at once. -/
theorem gwp_pure_steps [Inhabited State] {n : Nat} (hpure : e₁ -ᵖ->^[n + 1] e₂) :
    gwp S d J g g E e₂ Φ ⊢ gwp S d J r g E e₁ Φ := by
  induction n generalizing e₂ with
  | zero =>
    cases hpure with
    | tail y first last =>
      cases first
      exact gwp_pure_step last
  | succ n ih =>
    cases hpure with
    | tail y first last => exact (gwp_pure_step (r := g) last).trans (ih first)

/-- A nonempty sequence of pure steps, as given by an instance of `PureExec`; the reduct may use
the guarded hypothesis at once. -/
theorem gwp_pure_exec [Inhabited State] {φ : Prop} {n : Nat} [h : PureExec φ (n + 1) e₁ e₂]
    (hφ : φ) : gwp S d J g g E e₂ Φ ⊢ gwp S d J r g E e₁ Φ :=
  gwp_pure_steps (h.pureExec hφ)

omit [BIAffine PROP] in
/-- Monotonicity in the interface: a larger interface (one that includes the operations of the
other, pointwise) gives a weaker weakest precondition. -/
theorem gwp_mono_iface {J' : Iface PROP Nm Expr Val} (h : J ≤ J') :
    gwp S d J r g E e Φ ⊢ gwp S d J' r g E e Φ :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_mono_gen fun _ =>
    Lattice.pi_le_iff_entails.2 fun ⟨_, _, _⟩ => fupd_mono (or_mono .rfl (h _ _))) (E, e, Φ)

omit [BIAffine PROP] in
/-- A weakest precondition against the empty interface is one against any interface. -/
theorem gwp_of_empty : gwp S d ∅ r g E e Φ ⊢ gwp S d J r g E e Φ :=
  gwp_mono_iface fun _ _ => false_elim

end gwp

/-! ### Proof-mode instances -/

section gwpProofMode

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- `imod` on a masked update with an unchanged mask in a `gwp` goal at that mask. -/
instance (priority := high) elimModal_fupd_gwp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false (fupd S d E E P) P (gwp S d J r g E e Φ)
      (gwp S d J r g E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

/-- `imod` on a basic update in a `gwp` goal. -/
instance elimModal_bupd_gwp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false iprop(|==> P) P (gwp S d J r g E e Φ) (gwp S d J r g E e Φ) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

/-- `ihave`/`ispecialize` with a `>` pattern in a `gwp` goal. -/
instance addModal_fupd_gwp (P : PROP) : AddModal (fupd S d E E P) P (gwp S d J r g E e Φ) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

end gwpProofMode

/-! ## Coinduction

`gwp_cofix` is `Lattice.gpaco_cofix`: a candidate family `l` is added to the guarded hypothesis
while it is proved. Its hypotheses on the new guarded hypothesis `g'` are Lean-level
entailments, which survive any modality (for instance one whose introduction rule asks every
hypothesis of the context to have a rank); `gwp_coind` is its form in the proof mode. -/

section coind

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- **Coinduction**: a family `l` satisfies `gwp` with the guarded hypothesis `g` if it satisfies
`gwp` with every guarded hypothesis `g'` that contains `g` and `l`. -/
theorem gwp_cofix {l : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ g' : NSet Nm × Expr × (Val → PROP) → PROP, (∀ a, g a ⊢ g' a) → (∀ a, l a ⊢ g' a) →
      ∀ a, l a ⊢ gwp S d J r g' a.1 a.2.1 a.2.2) :
    l (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_cofix wpStep_monotone wpClo_monotone
    fun g' hg hl => Lattice.pi_le_iff_entails.2
      (h g' (Lattice.pi_le_iff_entails.1 hg) (Lattice.pi_le_iff_entails.1 hl))) (E, e, Φ)

omit [BIAffine PROP] in
/-- **Coinduction** for an indexed family of configurations `(E x, e x, Φ x)` under `I x`. -/
theorem gwp_cofix_indexed {A : Type _} {I : A → PROP} {E : A → NSet Nm} {e : A → Expr}
    {Φ : A → Val → PROP}
    (h : ∀ g' : NSet Nm × Expr × (Val → PROP) → PROP, (∀ a, g a ⊢ g' a) →
      (∀ x, I x ⊢ g' (E x, e x, Φ x)) → ∀ x, I x ⊢ gwp S d J r g' (E x) (e x) (Φ x))
    (x : A) : I x ⊢ gwp S d J r g (E x) (e x) (Φ x) := by
  have hl : ∀ y, I y ⊢ iprop(∃ z, ⌜((E y, e y, Φ y) : NSet Nm × Expr × (Val → PROP)) =
      (E z, e z, Φ z)⌝ ∧ I z) := fun y =>
    (and_intro (pure_intro rfl) .rfl).trans (exists_intro (Ψ := fun z =>
      iprop(⌜((E y, e y, Φ y) : NSet Nm × Expr × (Val → PROP)) = (E z, e z, Φ z)⌝ ∧ I z)) y)
  refine (hl x).trans (gwp_cofix (l := fun a => iprop(∃ z, ⌜a = (E z, e z, Φ z)⌝ ∧ I z))
    fun g' hg hl' a => ?_)
  refine exists_elim fun y => pure_elim_left fun ha => ?_
  subst ha
  exact h g' hg (fun z => (hl z).trans (hl' _)) y

/-- **Coinduction in the proof mode**: the configurations `(E x, e x, Φ x)` under `I x` satisfy
`gwp` with the guarded hypothesis `g` if they do with every guarded hypothesis `g'` that
contains `g` and themselves (`gwp_cofix_indexed`). -/
theorem gwp_coind {A : Type _} {I : A → PROP} {E : A → NSet Nm} {e : A → Expr}
    {Φ : A → Val → PROP} :
    □ (∀ g' : NSet Nm × Expr × (Val → PROP) → PROP, □ (∀ a, g a -∗ g' a) -∗
        □ (∀ x, I x -∗ g' (E x, e x, Φ x)) -∗ ∀ x, I x -∗ gwp S d J r g' (E x) (e x) (Φ x)) ⊢
      ∀ x, I x -∗ gwp S d J r g (E x) (e x) (Φ x) := by
  suffices h : ∀ P : PROP, (P ⊢ ∀ g' : NSet Nm × Expr × (Val → PROP) → PROP,
      □ (∀ a, g a -∗ g' a) -∗ □ (∀ x, I x -∗ g' (E x, e x, Φ x)) -∗
        ∀ x, I x -∗ gwp S d J r g' (E x) (e x) (Φ x)) →
      □ P ⊢ ∀ x, I x -∗ gwp S d J r g (E x) (e x) (Φ x) from h _ .rfl
  intro P hP
  have key := gwp_cofix_indexed (S := S) (d := d) (J := J) (r := r) (g := g)
    (I := fun x => iprop(□ P ∗ I x)) (E := E) (e := e) (Φ := Φ) fun g' hg hl x => by
      iintro ⟨#HP, HI⟩
      iapply hP $$ HP %g' [] [] %x HI
      · iintro !> %a Ha
        iapply hg a
        iexact Ha
      · iintro !> %z HI
        iapply hl z
        isplitl []
        · iexact HP
        · iexact HI
  iintro #HP %x HI
  iapply key x
  isplitl []
  · iexact HP
  · iexact HI

variable {X Y : NSet Nm × Expr × (Val → PROP) → PROP}

omit [BIAffine PROP] in
/-- Coinduction on the step, in the strong form: a family `Y` whose configurations take one step
into `X`, `Y` or `pwp` is below `pwp`. -/
theorem pwp_coind
    (h : ∀ a, Y a ⊢
      wpStep S d J (fun a => iprop(X a ∨ (Y a ∨ pwp S d J X a.1 a.2.1 a.2.2))) a) :
    Y (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  gwp_cofix (l := Y) fun _ hg hl ⟨_, _, _⟩ => (h _).trans <|
    (wpStep_mono (fun ⟨_, _, _⟩ => or_elim ((hg _).trans gwp_base)
      (or_elim ((hl _).trans gwp_base) (gwp_hyp_mono (fun _ => false_elim) hg))) _).trans
      gwp_step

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
  gwp_hyp_mono (fun _ => .rfl) h

omit [BIAffine PROP] in
/-- Accumulation into the hypothesis: a family `Y` each of whose configurations satisfies `pwp`
with the hypothesis `X` joined with `Y` satisfies `pwp` with the hypothesis `X`. A loop inside
a proof by `pwp` with hypothesis `X` is proved by taking its loop head as `Y`. -/
theorem pwp_acc
    (h : ∀ a, Y a ⊢ pwp S d J (fun a => iprop(X a ∨ Y a)) a.1 a.2.1 a.2.2) :
    Y (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  gwp_cofix (l := Y) fun _ hg hl a =>
    (h a).trans (gwp_hyp_mono (fun _ => .rfl) fun a => or_elim (hg a) (hl a))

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

end coind

section closed

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- The closed parameterized weakest precondition is one with its hypothesis guarded, against
any interface. -/
theorem cpwp_gwp : cpwp S d g E e Φ ⊢ gwp S d J r g E e Φ :=
  gwp_cofix (l := fun a => cpwp S d g a.1 a.2.1 a.2.2) fun _ hg hl ⟨_, _, _⟩ =>
    cpwp_unfold.1.trans <| (wpPre_mono (fun ⟨_, _, _⟩ =>
      or_elim ((hg _).trans gwp_base) ((hl _).trans gwp_base)) _).trans wpPre_gwp

omit [BIAffine PROP] in
/-- A closed weakest precondition is a weakest precondition against any interface, at any
hypotheses. -/
theorem cwp_gwp : cwp S d E e Φ ⊢ gwp S d J r g E e Φ :=
  cwp_cpwp.trans cpwp_gwp

omit [BIAffine PROP] in
/-- Total correctness gives the weakest precondition against any interface, at any
hypotheses. -/
theorem twp_gwp : twp S d E e Φ ⊢ gwp S d J r g E e Φ :=
  twp_cwp.trans cwp_gwp

end closed

/-! ## The weakest precondition with a coinduction hypothesis

The rules of `gwp` at `r = ⊥`, in the forms in which the hypothesis is used after a step of the
program or an operation of the interface, and in which an inner weakest precondition is at the
empty hypothesis. -/

section pwp

variable {X : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm} {e e₁ e₂ : Expr}
  {v : Val} {Φ Ψ : Val → PROP} {R : PROP}

omit [BIAffine PROP] in
/-- A step of the program into `X` or `pwp` is in `pwp`. -/
theorem wpPre_pwp :
    wpPre S d (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ⊢
      pwp S d J X E e Φ :=
  (wpPre_mono (fun ⟨_, _, _⟩ =>
    or_elim gwp_base (gwp_hyp_mono (fun _ => false_elim) fun _ => .rfl)) _).trans wpPre_gwp

omit [BIAffine PROP] in
/-- At the empty hypothesis, a step of the program into `pwp` is in `pwp`. -/
theorem wpPre_pwp_bot :
    wpPre S d (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ :=
  wpPre_gwp

omit [BIAffine PROP] in
/-- `pwp` is a pre-fixed point of the step functional: the hypothesis of the laws `wpPre_fp_*`
of `NoStepIndex/Program/Core.lean`. -/
theorem wpPre_pwp_fold (a : NSet Nm × Expr × (Val → PROP)) :
    wpPre S d (fun a => pwp S d J X a.1 a.2.1 a.2.2) a ⊢ pwp S d J X a.1 a.2.1 a.2.2 :=
  wpPre_gwp_fold a

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in `X` or `pwp` is in `pwp`. -/
theorem iface_pwp :
    J (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (J.mono (fun ⟨_, _, _⟩ =>
    or_elim gwp_base (gwp_hyp_mono (fun _ => false_elim) fun _ => .rfl)) _).trans iface_gwp

omit [BIAffine PROP] in
/-- At the empty hypothesis, an operation of the interface whose continuations are in `pwp` is
in `pwp`. -/
theorem iface_pwp_bot :
    J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ :=
  iface_gwp

omit [BIAffine PROP] in
/-- A step of the program into the coinduction hypothesis `X` is in `pwp`. -/
theorem wpPre_pwp_coind : wpPre S d X (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (wpPre_mono (fun ⟨_, _, _⟩ => gwp_base) _).trans wpPre_gwp

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in the coinduction hypothesis `X` is
in `pwp`. -/
theorem iface_pwp_coind : J X (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (J.mono (fun ⟨_, _, _⟩ => gwp_base) _).trans iface_gwp

omit [BIAffine PROP] in
/-- A masked update with an unchanged mask is absorbed by `pwp`. -/
theorem fupd_pwp : fupd S d E E (pwp S d J X E e Φ) ⊢ pwp S d J X E e Φ :=
  fupd_gwp

omit [BIAffine PROP] in
/-- A value whose postcondition holds after a masked update satisfies `pwp`. -/
theorem pwp_value_fupd : fupd S d E E (Φ v) ⊢ pwp S d J X E (ofVal v : Expr) Φ :=
  gwp_value_fupd

omit [BIAffine PROP] in
/-- A value satisfies `pwp` of a postcondition that holds of it. -/
theorem pwp_value : Φ v ⊢ pwp S d J X E (ofVal v : Expr) Φ :=
  gwp_value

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
  gwp_mono_iface h

omit [BIAffine PROP] in
/-- A weakest precondition against the empty interface is one against any interface. -/
theorem pwp_of_empty : pwp S d ∅ X E e Φ ⊢ pwp S d J X E e Φ :=
  gwp_of_empty

omit [BIAffine PROP] in
/-- A closed parameterized weakest precondition is one against any interface. -/
theorem cpwp_pwp : cpwp S d X E e Φ ⊢ pwp S d J X E e Φ :=
  cpwp_gwp

omit [BIAffine PROP] in
/-- A closed weakest precondition is a weakest precondition against any interface, at any
hypothesis. -/
theorem cwp_pwp : cwp S d E e Φ ⊢ pwp S d J X E e Φ :=
  cwp_gwp

omit [BIAffine PROP] in
/-- Total correctness gives the weakest precondition against any interface, at any
hypothesis. -/
theorem twp_pwp : twp S d E e Φ ⊢ pwp S d J X E e Φ :=
  twp_gwp

omit [BIAffine PROP] in
/-- Bind, with the continuation as a frame: an expression in an evaluation context satisfies
`pwp` if the expression satisfies `pwp` at the empty hypothesis with a postcondition from which
the context continues in `pwp`. -/
theorem pwp_bind_wand (ctx : Expr → Expr) [Context ctx] :
    pwp S d J ⊥ E e Ψ ∗ (∀ v, Ψ v -∗ pwp S d J X E (ctx (ofVal v)) Φ) ⊢
      pwp S d J X E (ctx e) Φ :=
  (sep_mono_left pwp_of_bot).trans (gwp_bind_wand ctx)

/-- Bind: the weakest precondition of an expression in an evaluation context, from that of the
expression at the empty hypothesis with the context's weakest precondition as its
postcondition. -/
theorem pwp_bind (ctx : Expr → Expr) [Context ctx] :
    pwp S d J ⊥ E e (fun v => pwp S d J X E (ctx (ofVal v)) Φ) ⊢ pwp S d J X E (ctx e) Φ :=
  pwp_of_bot.trans (gwp_bind ctx)

/-- Consequence: the postcondition is weakened through a masked update. -/
theorem pwp_strong_mono :
    pwp S d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ fupd S d E E (Ψ v)) ⊢ pwp S d J X E e Ψ :=
  (sep_mono_left pwp_of_bot).trans (gwp_strong_mono (NSet.Subset.refl E))

/-- Monotonicity in the postcondition. -/
theorem pwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : pwp S d J ⊥ E e Φ ⊢ pwp S d J X E e Ψ :=
  pwp_of_bot.trans (gwp_mono h)

/-- A masked update in the postcondition is absorbed. -/
theorem pwp_fupd : pwp S d J ⊥ E e (fun v => fupd S d E E (Φ v)) ⊢ pwp S d J X E e Φ :=
  pwp_of_bot.trans gwp_fupd

/-- The wand rule. -/
theorem pwp_wand : pwp S d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp S d J X E e Ψ :=
  (sep_mono_left pwp_of_bot).trans gwp_wand

/-- Framing on the left. -/
theorem pwp_frame_left : R ∗ pwp S d J ⊥ E e Φ ⊢ pwp S d J X E e fun v => iprop(R ∗ Φ v) :=
  (sep_mono_right pwp_of_bot).trans gwp_frame_left

/-- Framing on the right. -/
theorem pwp_frame_right : pwp S d J ⊥ E e Φ ∗ R ⊢ pwp S d J X E e fun v => iprop(Φ v ∗ R) :=
  (sep_mono_left pwp_of_bot).trans gwp_frame_right

/-- The mask may grow. -/
theorem pwp_mask_mono (hE : NSet.Subset E₁ E₂) : pwp S d J X E₁ e Φ ⊢ pwp S d J X E₂ e Φ :=
  gwp_mask_mono hE

end pwp

/-! ## Composable interfaces: the greatest fixed point

Against a composable interface the closure is weakly compatible with the step
(`wpClo_wcompatible`), so the weakest precondition at the empty hypotheses is the greatest
fixed point of the step (`pwp_eq_gfp`), and with no hypothesis usable at once it is one step
into `gwp` at the guarded hypothesis (`pwp_unfold`). -/

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The empty hypothesis is the least family. -/
theorem noHyp_eq_bot : (noHyp : NSet Nm × Expr × (Val → PROP) → PROP) = Lattice.bot :=
  Lattice.pi_bot_eq.symm

section composableGfp

variable [J.Composable] {X g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {v : Val} {Φ Ψ : Val → PROP}

/-- At the empty hypotheses, against a composable interface, the weakest precondition is the
greatest fixed point of the step, in the lattice of families. -/
theorem pwp_eq_lattice_gfp :
    (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) = Lattice.gfp (wpStep S d J) := by
  show Lattice.gpaco (wpStep S d J) (wpClo S d) noHyp noHyp = _
  rw [noHyp_eq_bot]
  exact Lattice.gpaco_bot wpStep_monotone wpClo_wcompatible

/-- At the empty hypotheses, against a composable interface, the weakest precondition is the
greatest fixed point of the step. -/
theorem pwp_eq_gfp : (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) = gfp (wpStep S d J) :=
  pwp_eq_lattice_gfp.trans (lattice_gfp_eq_gfp wpStep_mono)

/-- With no hypothesis usable at once, against a composable interface, the weakest
precondition is one step into `gwp` at the guarded hypothesis. -/
theorem pwp_eq_step :
    (fun a => pwp S d J X a.1 a.2.1 a.2.2) =
      wpStep S d J (fun a => gwp S d J X X a.1 a.2.1 a.2.2) := by
  show Lattice.gpaco (wpStep S d J) (wpClo S d) noHyp X = _
  rw [noHyp_eq_bot]
  exact Lattice.gpaco_bot_eq_step wpStep_monotone wpClo_wcompatible

/-- `pwp` unfolds to one step: a masked update, then a step of the program or an operation of
the interface, continuing in `gwp` with the hypothesis usable at once. -/
theorem pwp_unfold :
    pwp S d J X E e Φ ⊣⊢ wpStep S d J (fun a => gwp S d J X X a.1 a.2.1 a.2.2) (E, e, Φ) :=
  BiEntails.of_eq (congrFun pwp_eq_step (E, e, Φ))

/-- At the empty hypothesis, `pwp` unfolds to one step into itself. -/
theorem pwp_unfold_bot :
    pwp S d J ⊥ E e Φ ⊣⊢ wpStep S d J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) :=
  pwp_unfold

/-- A value satisfies `pwp` against a composable interface only if its postcondition holds after
a masked update. -/
theorem pwp_value_inv : pwp S d J X E (ofVal v : Expr) Φ ⊢ fupd S d E E (Φ v) := by
  refine (pwp_unfold.1.trans wpStep_elim).trans ((fupd_mono (or_elim ?_ ?_)).trans fupd_trans)
  · exact (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).1
  · exact iface_not_value.trans false_elim

omit [BIAffine PROP] [J.Composable] in
/-- One step of the weakest precondition, folded. -/
theorem wpStep_intro {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ)) ⊢ wpStep S d J W (E, e, Φ) :=
  .rfl

/-- Bind with a continuation that uses the guarded hypothesis at once, for a composable
interface: the expression `e`, which is not a value, satisfies `gwp` with no hypothesis usable
at once, and every value it returns continues under the context with the guarded hypothesis
usable at once (the return is reached by a step). This is how the implementation of a call is
linked under the evaluation context of its caller (`CallSpec.pwp_link_call`). -/
theorem gwp_bind_guarded {r : NSet Nm × Expr × (Val → PROP) → PROP} (ctx : Expr → Expr)
    [hctx : Context ctx] (he : toVal e = none) :
    gwp S d J ⊥ g E e Ψ ∗ (∀ v, Ψ v -∗ gwp S d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ := by
  refine Entails.trans ?_ gwp_step
  iintro ⟨H, HK⟩
  icases (pwp_unfold (X := g)).1 $$ H with H
  icases wpStep_elim $$ H with H
  iapply wpStep_intro
  imod H
  imodintro
  icases H with (H | HJ)
  · ileft
    rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill he), wpPre_of_toVal_none he]
    iintro %σ HSI
    imod H $$ HSI with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact Context.reducible_fill ctx hred
    iintro %obs %e₂' %σ₂ %efs %hstep
    obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv he hstep
    imod H $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, H, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H HK]
    · iapply gwp_bind_wand ctx
      isplitl [H]
      · iexact H
      · iexact HK
    · iexact Hefs
  · iright
    have hV : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗ gwp S d J g g E e' Ψ ∗
          ∀ v, Ψ v -∗ gwp S d J g g E (ctx (ofVal v)) Φ) ∨ gwp S d J g g a.1 a.2.1 a.2.2) ⊢
        gwp S d J g g a.1 a.2.1 a.2.2 := by
      intro a
      refine or_elim ?_ .rfl
      iintro ⟨%e', %ha, H, HK⟩
      subst ha
      iapply gwp_bind_wand ctx
      isplitl [H]
      · iexact H
      · iexact HK
    iapply J.mono hV
    iapply iface_ctx_frame (J := J) ctx (W := fun a => gwp S d J g g a.1 a.2.1 a.2.2) (Ψ := Ψ)
      (F := iprop(∀ v, Ψ v -∗ gwp S d J g g E (ctx (ofVal v)) Φ))
    isplitl [HJ]
    · iexact HJ
    · iexact HK

end composableGfp

section closedIface

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- Against the empty interface and at the empty hypothesis, the weakest precondition is the
closed one. -/
theorem pwp_empty : pwp S d ∅ ⊥ E e Φ ⊣⊢ cwp S d E e Φ := by
  refine ⟨?_, cwp_gwp⟩
  exact cwp_coind (X := fun a => pwp S d ∅ ⊥ a.1 a.2.1 a.2.2)
    fun ⟨_, _, _⟩ => (pwp_unfold_bot.1.trans wpStep_elim).trans
      ((fupd_mono (or_elim .rfl false_elim)).trans fupd_wpPre)

/-- For an atomic expression the masks may change around it: the invariants are opened before
its step and closed after it. The step is a step of the program, so inside the weakest
precondition is against the empty interface, at the empty hypothesis. (The inner weakest
precondition cannot be at the guarded hypothesis `g`: a configuration of `g` at the inner mask
is not one at the outer mask.) -/
theorem gwp_atomic [Atomic (State := State) .WeaklyAtomic e] :
    fupd S d E₁ E₂ (pwp S d ∅ ⊥ E₂ e (fun v => fupd S d E₂ E₁ (Φ v))) ⊢
      gwp S d J r g E₁ e Φ :=
  (fupd_mono pwp_empty.1).trans (cwp_atomic.trans cwp_gwp)

/-- `gwp_atomic` at the empty hypothesis usable at once. -/
theorem pwp_atomic {X : NSet Nm × Expr × (Val → PROP) → PROP}
    [Atomic (State := State) .WeaklyAtomic e] :
    fupd S d E₁ E₂ (pwp S d ∅ ⊥ E₂ e (fun v => fupd S d E₂ E₁ (Φ v))) ⊢ pwp S d J X E₁ e Φ :=
  gwp_atomic

/-- `imod` on a mask-changing update in a `gwp` goal at an atomic expression: the goal becomes
the weakest precondition against the empty interface, at the empty hypothesis, at the inner
mask. -/
instance elimModal_fupd_gwp_atomic (p : Bool) (io : InOut) (P : PROP) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (fupd S d E₁ E₂ P) P
      (gwp S d J r g E₁ e Φ) (pwp S d ∅ ⊥ E₂ e fun v => fupd S d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans
      (by haveI := h; exact gwp_atomic)

end closedIface

/-! ## Simulation

The image of a weakest precondition under a left adjoint `ρ` (a Galois connection) into another
complete lattice that maps the closure `wpClo S d` into a closure `clo₂` is below `gpaco` of a
step `F₂` up to `clo₂` (for instance a weakest precondition over another domain, against another
interface, or in another logic):

* `gwp_sim`, at any hypotheses, if the image of one step from every family `x` is below the
  target with the image of `x` as its guarded hypothesis (the step is simulated parametrically);
* `pwp_bot_sim`, at the empty hypotheses, if the image of one step from the weakest precondition
  itself is below the target at every guarded hypothesis that contains the image of the weakest
  precondition. Against every interface: no compatibility of the closure with the step is needed,
  since the weakest precondition at the empty hypotheses is always below the closure of one step
  from itself (`Lattice.gpaco_bot_le_rclo_step`). -/

section simulation

variable {L₂ : Type _} [Lattice.CompleteLattice L₂] {F₂ clo₂ : L₂ → L₂}
  {ρ : (NSet Nm × Expr × (Val → PROP) → PROP) → L₂}
  {ρ' : L₂ → NSet Nm × Expr × (Val → PROP) → PROP}
  {r g : NSet Nm × Expr × (Val → PROP) → PROP} {r₂ g₂ : L₂}

omit [BIAffine PROP] in
/-- **Simulation.** For a Galois connection `ρ x ≤ y ↔ x ≤ ρ' y` whose left adjoint maps the
closure of the weakest precondition into `clo₂` (`hclo`) and one step into
`gpaco F₂ clo₂ r₂ (ρ x)` (`hstep`), the image of `gwp S d J r g` is below `gpaco F₂ clo₂ r₂ g₂`
when the image of `r` is (`hr`) and the image of `g` is below `g₂` (`hg`). -/
theorem gwp_sim (hF₂ : Lattice.Monotone F₂) (hclo₂ : Lattice.Monotone clo₂)
    (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y)
    (hclo : ∀ x, ρ (wpClo S d x) ≤ clo₂ (ρ x))
    (hstep : ∀ x, ρ (wpStep S d J x) ≤ Lattice.gpaco F₂ clo₂ r₂ (ρ x))
    (hr : ρ r ≤ Lattice.gpaco F₂ clo₂ r₂ g₂) (hg : ρ g ≤ g₂) :
    ρ (fun a => gwp S d J r g a.1 a.2.1 a.2.2) ≤ Lattice.gpaco F₂ clo₂ r₂ g₂ :=
  Lattice.gpaco_sim wpStep_monotone hF₂ hclo₂ hρ hclo hstep hr hg

omit [BIAffine PROP] in
/-- The weakest precondition at the empty hypotheses, as a family, is `gpaco` at the least
hypotheses. -/
theorem pwp_bot_eq_gpaco :
    (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) =
      Lattice.gpaco (wpStep S d J) (wpClo S d) Lattice.bot Lattice.bot := by
  show Lattice.gpaco (wpStep S d J) (wpClo S d) noHyp noHyp = _
  rw [noHyp_eq_bot]

omit [BIAffine PROP] in
/-- **Simulation from the weakest precondition at the empty hypotheses.** For a Galois connection
`ρ x ≤ y ↔ x ≤ ρ' y` whose left adjoint maps the closure of the weakest precondition into `clo₂`
(`hclo`), the image of the weakest precondition at the empty hypotheses is below
`gpaco F₂ clo₂ r₂ g₂` if the image of one step from it is below `gpaco F₂ clo₂ r₂ g₂'` for every
`g₂' ≥ g₂` that contains the image of the weakest precondition (`Lattice.gpaco_bot_sim`).
Against every interface: the closure need not be compatible with the step. -/
theorem pwp_bot_sim (hF₂ : Lattice.Monotone F₂) (hclo₂ : Lattice.Monotone clo₂)
    (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y)
    (hclo : ∀ x, ρ (wpClo S d x) ≤ clo₂ (ρ x))
    (h : ∀ g₂', g₂ ≤ g₂' → ρ (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) ≤ g₂' →
      ρ (wpStep S d J fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) ≤
        Lattice.gpaco F₂ clo₂ r₂ g₂') :
    ρ (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) ≤ Lattice.gpaco F₂ clo₂ r₂ g₂ := by
  rw [pwp_bot_eq_gpaco] at h ⊢
  exact Lattice.gpaco_bot_sim wpStep_monotone hF₂ hclo₂ hρ hclo h

end simulation

/-! ## Joint monotonicity

The weakest precondition is monotone in its whole world at once: the domain may grow, the
decoder may change as long as every masked update stays one, the interface and the hypotheses
may be weakened, and the mask may grow (`gwp_sim` with the identity). Forked threads run at the
mask of the domain, which grows with it. No condition on the interface. -/

section world

variable {S' : NSet Nm} {d' : K → PROP} {J' : Iface PROP Nm Expr Val}
  {r g r' g' X X' : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- Joint monotonicity: a weakest precondition over the domain `S` at the decoder `d`, against
the interface `J`, with the hypotheses `r` and `g`, at the mask `E`, is one over a larger domain
`S'` at a decoder `d'` whose masked updates include those of `d` (`hfupd`), against an interface
`J'` that includes `J` (`hJ`), with larger hypotheses (`hr`, `hg`), at a larger mask `E'`. -/
theorem gwp_mono_world (hS : NSet.Subset S S')
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hJ : ∀ W a, J W a ⊢ J' W a) (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a)
    (hE : NSet.Subset E E') :
    gwp S d J r g E e Φ ⊢ gwp S' d' J' r' g' E' e Φ := by
  refine Entails.trans ?_ (gwp_mask_mono hE)
  refine Lattice.pi_le_iff_entails.1 (gwp_sim (ρ := fun x => x) (ρ' := fun x => x)
    (F₂ := wpStep S' d' J') (clo₂ := wpClo S' d') (r₂ := r') (g₂ := g') wpStep_monotone
    wpClo_monotone (fun _ _ => Iff.rfl) ?_ ?_ (Lattice.pi_le_iff_entails.2 fun a =>
      (hr a).trans (Lattice.pi_le_iff_entails.1 Lattice.gpaco_base a))
    (Lattice.pi_le_iff_entails.2 hg)) (E, e, Φ)
  · exact fun x => Lattice.pi_le_iff_entails.2 (wpClo_mono_world (W := x) hfupd)
  · intro x
    have hfork : ∀ e₁ Φ₁, x (S, e₁, Φ₁) ⊢
        Lattice.gupaco (wpStep S' d' J') (wpClo S' d') x (S', e₁, Φ₁) := by
      intro e₁ Φ₁
      iintro H
      iapply wpClo_gupaco_apply
      iapply weakenClo_wpClo
      iapply weakenClo_intro hS (Ψ := Φ₁)
      isplitl [H]
      · iapply le_gupaco_apply
        iexact H
      · iintro %v Hv
        imodintro
        iexact Hv
    refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
    refine ((hfupd _ _ _).trans (fupd_mono (or_mono ?_ ?_))).trans
      (Lattice.pi_le_iff_entails.1 (Lattice.gpaco_step wpStep_monotone) (E₀, e₀, Φ₀))
    · exact wpPre_mono_world hfupd (NSet.Subset.refl E₀) (fun _ _ => le_gupaco_apply _) hfork
    · exact (hJ _ _).trans (J'.mono (fun a => le_gupaco_apply a) _)

/-- Joint monotonicity of `pwp`. -/
theorem pwp_mono_world (hS : NSet.Subset S S')
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hJ : ∀ W a, J W a ⊢ J' W a) (hX : ∀ a, X a ⊢ X' a) (hE : NSet.Subset E E') :
    pwp S d J X E e Φ ⊢ pwp S' d' J' X' E' e Φ :=
  gwp_mono_world hS hfupd hJ (fun _ => .rfl) hX hE

/-- A weakest precondition over a domain is one over any larger domain. -/
theorem pwp_mono_domain (h : NSet.Subset S S') : pwp S d J X E e Φ ⊢ pwp S' d J X E e Φ :=
  pwp_mono_world h (fun _ _ _ => fupd_mono_domain h) (fun _ _ => .rfl) (fun _ => .rfl)
    (NSet.Subset.refl E)

/-- Reuse over a larger domain (note 1, §5): a weakest precondition over the domain `S` is one
over any enlargement `S ∪ T`, at any enlargement `E ∪ F` of the mask. Forked threads go from
the mask `S` to the mask `S ∪ T`. -/
theorem pwp_lift_domain {T F : NSet Nm} :
    pwp S d J X E e Φ ⊢ pwp (NSet.union S T) d J X (NSet.union E F) e Φ :=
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
/-- The rule of a call: a call that satisfies the call specification, with the weakest
preconditions that it mentions at the guarded hypothesis usable at once (the call is an
operation, after which the guarded hypothesis is usable), satisfies `gwp` against the interface
of the specification. -/
theorem gwp_call {r g : NSet Nm × Expr × (Val → PROP) → PROP} :
    C.spec (fun a => gwp S d C.iface g g a.1 a.2.1 a.2.2) E e Φ ⊢ gwp S d C.iface r g E e Φ :=
  (C.mono_post fun _ => gwp_value).trans <|
    (iface_intro (W := fun a => gwp S d C.iface g g a.1 a.2.1 a.2.2)).trans iface_gwp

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

omit [BIAffine PROP] in
/-- A weakest precondition with a coinduction hypothesis is one at which that hypothesis is
usable at once. -/
theorem gwp_of_pwp {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
    {Φ : Val → PROP} : pwp S d J X E e Φ ⊢ gwp S d J X X E e Φ :=
  gwp_of_guard fun _ => false_elim

/-! ## A change of interface under a persistent proposition

`gwp_mono_iface` changes the interface along a pure containment. A containment may hold only in
the presence of a persistent resource `P` (the token of an instance of a family, which a static
interface asks for at each call): then `P` is carried along, into the reduct and the forked
threads of every step of the program (`wpPre_sep_persistent`), into the continuations of every
operation, which needs the interface to frame `P` (`Iface.PersFrame`), and through the closure
(`gwp_sim` with the map `P ∗ ·`, whose right adjoint is `P -∗ ·`). No condition on the
interfaces. -/

section persFrame

variable {R : PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- Framing a proposition `P` onto a family is a left adjoint, with the wand from `P` as its
right adjoint: the Galois connection of the simulations along a frame (`gwp_mono_iface_pers`,
`pwp_link_frame`). -/
theorem frame_galois {P : PROP} (x y : NSet Nm × Expr × (Val → PROP) → PROP) :
    (fun a => iprop(P ∗ x a)) ≤ y ↔ x ≤ fun a => iprop(P -∗ y a) := by
  rw [Lattice.pi_le_iff_entails, Lattice.pi_le_iff_entails]
  exact ⟨fun h a => wand_intro (sep_comm.1.trans (h a)), fun h a => wand_elim_swap (h a)⟩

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

omit [ProgramG PROP State Val] in
/-- A persistent proposition enters the closure of the weakest precondition. -/
theorem wpClo_sep_persistent [Persistent R] {W : NSet Nm × Expr × (Val → PROP) → PROP}
    (a : NSet Nm × Expr × (Val → PROP)) :
    R ∗ wpClo S d W a ⊢ wpClo S d (fun a => iprop(R ∗ W a)) a := by
  obtain ⟨E, e, Φ⟩ := a
  refine sep_or_left.1.trans (or_mono ?_ (sep_or_left.1.trans (or_mono ?_ fupd_frame_left)))
  · dsimp only [bindClo]
    iintro ⟨#HR, %ctx, %e₀, %Ψ, %h, H, HK⟩
    iexists ctx, e₀, Ψ
    isplitr
    · ipureintro; exact h
    isplitl [H]
    · isplitr
      · iexact HR
      · iexact H
    · iintro %v HΨ
      isplitr
      · iexact HR
      · iapply HK
        iexact HΨ
  · dsimp only [weakenClo]
    iintro ⟨#HR, %E', %Ψ, %h, H, HK⟩
    iexists E', Ψ
    isplitr
    · ipureintro; exact h
    isplitl [H]
    · isplitr
      · iexact HR
      · iexact H
    · iexact HK

/-- Monotonicity in the interface under a persistent proposition: if, given `P`, every operation
of `J` is an operation of `J'` whose continuations receive `P` (`h`), then `P` and a weakest
precondition against `J` give one against `J'`, at the same hypotheses. The containment of a
per-instance interface in a family over tokens, under the token, is of this form
(`pwp_of_instance`, `NoStepIndex/Program/Compose.lean`). -/
theorem gwp_mono_iface_pers {P : PROP} [Persistent P] {J' : Iface PROP Nm Expr Val}
    {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ W a, P ∗ J W a ⊢ J' (fun a => iprop(P ∗ W a)) a) :
    P ∗ gwp S d J r g E e Φ ⊢ gwp S d J' r g E e Φ := by
  refine Lattice.pi_le_iff_entails.1 (gwp_sim (ρ := fun x a => iprop(P ∗ x a))
    (ρ' := fun y a => iprop(P -∗ y a)) (F₂ := wpStep S d J') (clo₂ := wpClo S d) (r₂ := r)
    (g₂ := g) wpStep_monotone wpClo_monotone frame_galois ?_ ?_ ?_ ?_) (E, e, Φ)
  · exact fun x => Lattice.pi_le_iff_entails.2 (wpClo_sep_persistent (W := x))
  · intro x
    refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
    show iprop(P ∗ wpStep S d J x (E₀, e₀, Φ₀)) ⊢
      gwp S d J' r (fun a => iprop(P ∗ x a)) E₀ e₀ Φ₀
    refine (sep_mono_right wpStep_elim).trans (Entails.trans ?_ gwp_step)
    refine fupd_frame_left.trans ((fupd_mono (sep_or_left.1.trans (or_mono ?_ ?_))).trans
      wpStep_intro)
    · exact wpPre_sep_persistent.trans
        (wpPre_mono (fun ⟨_, _, _⟩ => gwp_base (r := fun a => iprop(P ∗ x a))) _)
    · exact (h _ _).trans (J'.mono (fun ⟨_, _, _⟩ => gwp_base (r := fun a => iprop(P ∗ x a))) _)
  · exact Lattice.pi_le_iff_entails.2 fun ⟨_, _, _⟩ => sep_elim_right.trans gwp_base
  · exact Lattice.pi_le_iff_entails.2 fun _ => sep_elim_right

/-- `gwp_mono_iface_pers` at the empty hypothesis usable at once. -/
theorem pwp_mono_iface_pers {P : PROP} [Persistent P] {J' : Iface PROP Nm Expr Val}
    {X : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ W a, P ∗ J W a ⊢ J' (fun a => iprop(P ∗ W a)) a) :
    P ∗ pwp S d J X E e Φ ⊢ pwp S d J' X E e Φ :=
  gwp_mono_iface_pers h

end persFrame

/-! ## Linking

Linking is simulation from the client's weakest precondition at the empty hypotheses
(`pwp_bot_sim`): a map `ρ` from the client's families to the linked program's, a left adjoint that
commutes with the closures, carries the client's judgment into the linked program's if one step
of the client, under `ρ`, is a weakest precondition of the linked program whose guarded hypothesis
contains the image of the client's judgment. A step of the program is one over `S ∪ T`, with the
handles framed into the reduct and the forked threads (which go from the mask `S` to the mask
`S ∪ T`); an operation of the client's interface is the obligation of the implementation. No
compatibility of the client's closure with its step is needed, so no law of the client's
interface is needed for that.

* `pwp_link_frame`, along the map `R ∗ ·`: against **any** client interface `J`, if every
  operation of `J`, at every mask at which `J` offers it, is implemented over `S ∪ T` at that
  mask, with the client's judgment with the handles as the guarded hypothesis. An interface
  whose operations need the names of the library in the mask says so in its operations.
* `pwp_link`, along the map `linkMap T R` (the handles, at the masks that contain `T`, closed
  upward in the mask), whose image of the client's judgment is the *linked family* `linked`
  (`linkMap_pwp`): client code against `J` over `S` with the handles `R`, at a mask that contains
  `T`. The obligation is asked only at the masks that contain `T`, so the client's interface must
  be monotone in the mask (`Iface.MaskMono`): an operation used at a smaller mask is implemented
  at the mask of the target. Without it the statement is false: against the interface with the
  one operation `J W (E, e, Φ) := ⌜E = ∅⌝` the obligation is empty for nonempty `T`, while the
  client's judgment holds of every expression at every mask (the operation at the mask `∅`, then
  the growth of the mask). `pwp_link_mask_union` is its form for a client at any mask.

A proof of an operation of `J` by the implementation (`hlink` of `pwp_link`) is a weakest
precondition over `S ∪ T` whose guarded hypothesis is the linked family: after its first step it
may return to client code in tail position (`linked_intro`, with `gwp_base`), or run client code
under an evaluation context of its own with a continuation (`linked_intro_ctx`, by the bind
closure), and that continuation may run client code again in the same way. Nothing else is needed
of the family: bind, weakening and masked updates are closures of the judgment, so `linked` is a
plain family, not a fixed point. A step of the client with the handles is a step over `S ∪ T` into
`linked`, at the same mask (`wpPre_linked`).

`CallSpec.pwp_link_call` is the form of `pwp_link` for a call specification, with one obligation
per call and no evaluation context of the client (the context is put back by
`gwp_bind_guarded`, for a composable residual interface). -/

section linking

variable {J' : Iface PROP Nm Expr Val} {T : NSet Nm} {R : PROP} {E : NSet Nm} {e : Expr}
  {Φ Ψ : Val → PROP}

/-- The linked family, the guarded hypothesis of linking (`pwp_link`): client code against `J`
over `S` with the handles `R`, at a mask that contains `T`. -/
def linked (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val) (T : NSet Nm)
    (R : PROP) : NSet Nm × Expr × (Val → PROP) → PROP := fun a =>
  iprop(⌜NSet.Subset T a.1⌝ ∗ R ∗ pwp S d J ⊥ a.1 a.2.1 a.2.2)

omit [BIAffine PROP] in
/-- The linked family at a configuration. -/
theorem linked_eq :
    linked S d J T R (E, e, Φ) = iprop(⌜NSet.Subset T E⌝ ∗ R ∗ pwp S d J ⊥ E e Φ) :=
  rfl

omit [BIAffine PROP] in
/-- The handles and client code against `J` over `S`, at a mask `E` that contains `T`, are in the
linked family at the mask `E`. -/
theorem linked_intro (hE : NSet.Subset T E) :
    R ∗ pwp S d J ⊥ E e Φ ⊢ linked S d J T R (E, e, Φ) := by
  rw [linked_eq]
  iintro ⟨HR, Hwp⟩
  isplitr
  · ipureintro; exact hE
  isplitl [HR]
  · iexact HR
  · iexact Hwp

omit [BIAffine PROP] in
/-- Running client code under an evaluation context of the implementation: the handles, the
weakest precondition of the client code `e₀` against `J` over `S` at a mask `E` that contains
`T`, and a continuation of the implementation for the values it returns give the
implementation at `ctx e₀`, with the linked family usable at once. -/
theorem linked_intro_ctx (ctx : Expr → Expr) [Context ctx] (hE : NSet.Subset T E)
    {e₀ : Expr} :
    R ∗ pwp S d J ⊥ E e₀ Ψ ∗
      (∀ v, Ψ v -∗ gwp (NSet.union S T) d J' (linked S d J T R) (linked S d J T R) E
        (ctx (ofVal v)) Φ) ⊢
      gwp (NSet.union S T) d J' (linked S d J T R) (linked S d J T R) E (ctx e₀) Φ := by
  iintro ⟨HR, Hwp, HK⟩
  iapply gwp_bind_wand ctx (Ψ := Ψ)
  isplitl [HR Hwp]
  · iapply gwp_base
    iapply linked_intro hE
    isplitl [HR]
    · iexact HR
    · iexact Hwp
  · iexact HK

omit [BIAffine PROP] in
/-- The linked family is monotone in the client interface. -/
theorem linked_mono_iface {J₂ : Iface PROP Nm Expr Val} (h : J ≤ J₂)
    {a : NSet Nm × Expr × (Val → PROP)} :
    linked S d J T R a ⊢ linked S d J₂ T R a :=
  sep_mono_right (sep_mono_right (pwp_mono_iface h))

omit [BIAffine PROP] in
/-- The linked family is monotone in the handles. -/
theorem linked_mono_handle {R' : PROP} (h : R ⊢ R') {a : NSet Nm × Expr × (Val → PROP)} :
    linked S d J T R a ⊢ linked S d J T R' a :=
  sep_mono_right (sep_mono_left h)

/-- The linked family is closed under an evaluation context `ctx` of the client: a configuration
whose postcondition is the client's weakest precondition of `ctx` at the returned value is one
at `ctx e`. -/
theorem linked_bind_client (ctx : Expr → Expr) [Context ctx] :
    linked S d J T R (E, e, fun v => pwp S d J ⊥ E (ctx (ofVal v)) Φ) ⊢
      linked S d J T R (E, ctx e, Φ) :=
  sep_mono_right (sep_mono_right (pwp_bind ctx))

/-- The step case of linking: a step of the program over `S` into weakest preconditions against
`J` at the empty hypothesis, with the handles, is a weakest precondition over `S ∪ T`, against
any interface, with the linked family as its guarded hypothesis, at the same mask `E`, which
contains `T`. The reduct and every forked thread receive the handles; forked threads go from
the mask `S` to the mask `S ∪ T` (`pwp_mask_mono`). -/
theorem wpPre_linked [Persistent R] {r : NSet Nm × Expr × (Val → PROP) → PROP}
    (hE : NSet.Subset T E) :
    R ∗ wpPre S d (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
      gwp (NSet.union S T) d J' r (linked S d J T R) E e Φ :=
  wpPre_sep_persistent.trans <| (wpPre_mono_world
    (fun _ _ _ => fupd_mono_domain (NSet.subset_union_left S T)) (NSet.Subset.refl E)
    (fun _ _ => (linked_intro hE).trans gwp_base)
    (fun _ _ => ((sep_mono_right (pwp_mask_mono (NSet.subset_union_left S T))).trans
      (linked_intro (NSet.subset_union_right S T))).trans gwp_base)).trans wpPre_gwp

/-- **Linking against any interface.** A weakest precondition against any interface `J` over
`S`, with persistent handles `R`, is a weakest precondition against any residual interface `J'`
over `S ∪ T` at the same mask, provided every operation of `J`, at every mask at which `J` offers
it, is implemented over `S ∪ T` at that mask by a weakest precondition against `J'` whose guarded
hypothesis is the client's weakest precondition with the handles (`hlink`). No law of `J` is
needed and no condition relates `S`, `T` and the mask. (`pwp_bot_sim` along the frame `R ∗ ·`: a
step of the client is a step over `S ∪ T`, its forked threads go from the mask `S` to the mask
`S ∪ T`; an operation is `hlink`.) An interface whose operations need the names `T` in the mask
says so in its operations; `pwp_link` is the form in which the obligation is asked only at the
masks that contain `T`. -/
theorem pwp_link_frame [Persistent R]
    (hlink : ∀ E e Φ, R ∗ J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
      pwp (NSet.union S T) d J' (fun a => iprop(R ∗ pwp S d J ⊥ a.1 a.2.1 a.2.2)) E e Φ) :
    R ∗ pwp S d J ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ E e Φ := by
  have hST : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd (NSet.union S T) d E₁ E₂ P :=
    fun _ _ _ => fupd_mono_domain (NSet.subset_union_left S T)
  refine Lattice.pi_le_iff_entails.1 (pwp_bot_sim (ρ := fun x a => iprop(R ∗ x a))
    (ρ' := fun y a => iprop(R -∗ y a)) (F₂ := wpStep (NSet.union S T) d J')
    (clo₂ := wpClo (NSet.union S T) d) (r₂ := ⊥) (g₂ := ⊥) wpStep_monotone wpClo_monotone
    frame_galois (fun x => Lattice.pi_le_iff_entails.2 fun a =>
      (wpClo_sep_persistent a).trans (wpClo_mono_world hST a))
    fun g' _ hl => ?_) (E, e, Φ)
  have hl' : ∀ a, iprop(R ∗ pwp S d J ⊥ a.1 a.2.1 a.2.2) ⊢ g' a := Lattice.pi_le_iff_entails.1 hl
  refine Lattice.pi_le_iff_entails.2 fun ⟨E', e', Φ'⟩ => ?_
  show iprop(R ∗ wpStep S d J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E', e', Φ')) ⊢
    gwp (NSet.union S T) d J' ⊥ g' E' e' Φ'
  iintro ⟨#HR, H⟩
  icases wpStep_elim $$ H with H
  imod hST _ _ _ $$ H with H
  icases H with (H | H)
  · iapply wpPre_gwp
    iapply wpPre_mono_world hST (NSet.Subset.refl E')
      (W := fun a => iprop(R ∗ pwp S d J ⊥ a.1 a.2.1 a.2.2))
      (W' := fun a => gwp (NSet.union S T) d J' g' g' a.1 a.2.1 a.2.2)
      (fun _ _ => (hl' _).trans gwp_base)
      (fun _ _ => (hl' _).trans (gwp_base.trans (gwp_mask_mono (NSet.subset_union_left S T))))
    iapply wpPre_sep_persistent
    isplitl []
    · iexact HR
    · iexact H
  · iapply gwp_hyp_mono (fun _ => .rfl) hl'
    iapply hlink
    isplitl []
    · iexact HR
    · iexact H

/-- The linking map: a family `x` of the client with the handles `R`, at the masks that contain
`T`, closed upward in the mask. `pwp_link` is simulation along it; its image of the client's
weakest precondition is the linked family (`linkMap_pwp`). -/
def linkMap (T : NSet Nm) (R : PROP) (x : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP := fun a =>
  iprop(⌜NSet.Subset T a.1⌝ ∗ R ∗ ∃ E', ⌜NSet.Subset E' a.1⌝ ∗ x (E', a.2.1, a.2.2))

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- A configuration of `x` with the handles is in the linking map at every larger mask that
contains `T`. -/
theorem linkMap_intro {x : NSet Nm × Expr × (Val → PROP) → PROP} {E₁ : NSet Nm}
    (hT : NSet.Subset T E) (hE : NSet.Subset E₁ E) :
    R ∗ x (E₁, e, Φ) ⊢ linkMap T R x (E, e, Φ) := by
  dsimp only [linkMap]
  iintro ⟨HR, Hx⟩
  isplitr
  · ipureintro; exact hT
  isplitl [HR]
  · iexact HR
  iexists E₁
  isplitr
  · ipureintro; exact hE
  · iexact Hx

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The linking map is a left adjoint. -/
theorem linkMap_galois (x y : NSet Nm × Expr × (Val → PROP) → PROP) :
    linkMap T R x ≤ y ↔ x ≤ fun a => iprop(∀ E, ⌜NSet.Subset a.1 E⌝ -∗ ⌜NSet.Subset T E⌝ -∗
      R -∗ y (E, a.2.1, a.2.2)) := by
  rw [Lattice.pi_le_iff_entails, Lattice.pi_le_iff_entails]
  constructor
  · rintro h ⟨E₁, e₁, Φ₁⟩
    iintro Hx %E₂ %hE %hT HR
    iapply h (E₂, e₁, Φ₁)
    iapply linkMap_intro hT hE
    isplitl [HR]
    · iexact HR
    · iexact Hx
  · rintro h ⟨E₂, e₂, Φ₂⟩
    dsimp only [linkMap]
    iintro ⟨%hT, HR, %E₁, %hE, Hx⟩
    iapply (h (E₁, e₂, Φ₂)) $$ Hx %E₂ %hE %hT HR

omit [ProgramG PROP State Val] in
/-- The linking map carries the closure over `S` into the closure over `S ∪ T`: it is closed
upward in the mask, so bind and the masked update move to the larger mask, and the smaller mask
of a weakening is absorbed by the map. -/
theorem linkMap_wpClo [Persistent R] (x : NSet Nm × Expr × (Val → PROP) → PROP)
    (a : NSet Nm × Expr × (Val → PROP)) :
    linkMap T R (wpClo S d x) a ⊢ wpClo (NSet.union S T) d (linkMap T R x) a := by
  obtain ⟨E, e, Φ⟩ := a
  have hST : ∀ {E₁ E₂ : NSet Nm} {P : PROP}, fupd S d E₁ E₂ P ⊢ fupd (NSet.union S T) d E₁ E₂ P :=
    fupd_mono_domain (NSet.subset_union_left S T)
  show iprop(⌜NSet.Subset T E⌝ ∗ R ∗ ∃ E₁, ⌜NSet.Subset E₁ E⌝ ∗
      (bindClo x (E₁, e, Φ) ∨ weakenClo S d x (E₁, e, Φ) ∨ fupdClo S d x (E₁, e, Φ))) ⊢
    iprop(bindClo (linkMap T R x) (E, e, Φ) ∨ weakenClo (NSet.union S T) d (linkMap T R x) (E, e, Φ) ∨
      fupdClo (NSet.union S T) d (linkMap T R x) (E, e, Φ))
  iintro ⟨%hT, #HR, %E₁, %hE, (H | H | H)⟩
  · ileft
    dsimp only [bindClo]
    icases H with ⟨%ctx, %e₀, %Ψ, %h, H, HK⟩
    iexists ctx, e₀, Ψ
    isplitr
    · ipureintro; exact h
    isplitl [H]
    · iapply linkMap_intro hT hE
      isplitr
      · iexact HR
      · iexact H
    · iintro %v HΨ
      iapply linkMap_intro hT hE
      isplitr
      · iexact HR
      · iapply HK
        iexact HΨ
  · iright
    ileft
    dsimp only [weakenClo]
    icases H with ⟨%E₂, %Ψ, %h, H, HK⟩
    iexists E, Ψ
    isplitr
    · ipureintro; exact NSet.Subset.refl E
    isplitl [H]
    · iapply linkMap_intro hT (h.trans hE)
      isplitr
      · iexact HR
      · iexact H
    · iintro %v HΨ
      iapply hST
      iapply fupd_mask_mono (h.trans hE)
      iapply HK
      iexact HΨ
  · iright
    iright
    dsimp only [fupdClo]
    iapply hST
    iapply fupd_mask_mono hE
    iapply fupd_mono (linkMap_intro hT hE)
    iapply fupd_frame_left
    isplitr
    · iexact HR
    · iexact H

/-- The image of the client's weakest precondition under the linking map is the linked family:
a configuration of the client at a smaller mask is one at the larger mask (`pwp_mask_mono`). -/
theorem linkMap_pwp {a : NSet Nm × Expr × (Val → PROP)} :
    linkMap T R (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) a ⊣⊢ linked S d J T R a := by
  obtain ⟨E, e, Φ⟩ := a
  constructor
  · dsimp only [linkMap]
    iintro ⟨%hT, HR, %E₁, %hE, H⟩
    iapply linked_intro hT
    isplitl [HR]
    · iexact HR
    · iapply pwp_mask_mono hE
      iexact H
  · rw [linked_eq]
    iintro ⟨%hT, HR, H⟩
    iapply linkMap_intro hT (NSet.Subset.refl E)
    isplitl [HR]
    · iexact HR
    · iexact H

/-- **Linking.** A weakest precondition against an interface `J` that is monotone in the mask,
over `S`, with the persistent handles `R` of the invariants named in `T`, at a mask `E` that
contains `T`, is a weakest precondition against any residual interface `J'` over `S ∪ T` at the
same mask, provided every operation of `J` at a mask that contains `T` is implemented over
`S ∪ T` at that mask by a weakest precondition against `J'` whose guarded hypothesis is the
linked family (`hlink`). No condition relates `S` and `T`. The implementation may open the
invariants named in `T`; it may return to client code in tail position (`linked_intro`), or run
it under an evaluation context of its own with a continuation (`linked_intro_ctx`), and that
continuation may run client code again in the same way. With `J' = ∅` the result is a closed
program. (`pwp_bot_sim` along `linkMap T R`: a step of the client at a mask below a mask that
contains `T` is a step at the larger mask; an operation is moved to the larger mask by
`Iface.MaskMono` and implemented by `hlink`.) -/
theorem pwp_link [J.MaskMono] [Persistent R]
    (hlink : ∀ E e Φ, NSet.Subset T E →
      R ∗ J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union S T) d J' (linked S d J T R) E e Φ)
    (hE : NSet.Subset T E) :
    R ∗ pwp S d J ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ E e Φ := by
  have hST : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd (NSet.union S T) d E₁ E₂ P :=
    fun _ _ _ => fupd_mono_domain (NSet.subset_union_left S T)
  refine (linkMap_intro hE (NSet.Subset.refl E)).trans (Lattice.pi_le_iff_entails.1
    (pwp_bot_sim (ρ := linkMap T R) (F₂ := wpStep (NSet.union S T) d J')
      (clo₂ := wpClo (NSet.union S T) d) (r₂ := ⊥) (g₂ := ⊥) wpStep_monotone wpClo_monotone
      linkMap_galois (fun x => Lattice.pi_le_iff_entails.2 (linkMap_wpClo x))
      fun g' _ hl => ?_) (E, e, Φ))
  have hl' : ∀ a, linkMap T R (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) a ⊢ g' a :=
    Lattice.pi_le_iff_entails.1 hl
  refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
  show iprop(⌜NSet.Subset T E₀⌝ ∗ R ∗ ∃ E₁, ⌜NSet.Subset E₁ E₀⌝ ∗
      wpStep S d J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E₁, e₀, Φ₀)) ⊢
    gwp (NSet.union S T) d J' ⊥ g' E₀ e₀ Φ₀
  iintro ⟨%hT, #HR, %E₁, %hE₁, H⟩
  icases wpStep_elim $$ H with H
  ihave H := (fupd_mask_mono hE₁).trans (hST _ _ _) $$ H
  imod H
  icases H with (H | H)
  · iapply wpPre_gwp
    iapply wpPre_mono_world hST hE₁ (W := fun a => iprop(R ∗ pwp S d J ⊥ a.1 a.2.1 a.2.2))
      (W' := fun a => gwp (NSet.union S T) d J' g' g' a.1 a.2.1 a.2.2)
      (fun _ _ => (linkMap_intro hT hE₁).trans ((hl' _).trans gwp_base))
      (fun _ _ => (linkMap_intro (NSet.subset_union_right S T)
        (NSet.subset_union_left S T)).trans ((hl' _).trans gwp_base))
    iapply wpPre_sep_persistent
    isplitl []
    · iexact HR
    · iexact H
  · iapply gwp_hyp_mono (fun _ => .rfl) fun a => linkMap_pwp.2.trans (hl' a)
    iapply hlink E₀ e₀ Φ₀ hT
    isplitl []
    · iexact HR
    · iapply iface_mask_mono (J := J) (W := fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2)
        (fun _ _ _ _ h => pwp_mask_mono h) hE₁
      iexact H

/-- `pwp_link` for a client at any mask `E`: the result is at the mask `E ∪ T`, to which the
client's weakest precondition is raised first (`pwp_mask_mono`). -/
theorem pwp_link_mask_union [J.MaskMono] [Persistent R]
    (hlink : ∀ E e Φ, NSet.Subset T E →
      R ∗ J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union S T) d J' (linked S d J T R) E e Φ) :
    R ∗ pwp S d J ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  (sep_mono_right (pwp_mask_mono (NSet.subset_union_left E T))).trans
    (pwp_link hlink (NSet.subset_union_right E T))

/-- **Linking a call specification**: a weakest precondition against the interface of the call
specification `C` over `S`, with the persistent handles `R` of the invariants named in `T`, at a
mask `E` that contains `T`, is a weakest precondition against a composable residual interface
`J'` over `S ∪ T` at the same mask, provided every call at a mask that contains `T` satisfies its
specification over `S ∪ T` at that mask, for an arbitrary postcondition `Q`, as a weakest
precondition whose guarded hypothesis is the linked family (`hcall`). The evaluation context of
the call does not appear: the client's continuation is put back around the implementation after
its first step (`gwp_bind_guarded`, which needs `J'` composable). -/
theorem CallSpec.pwp_link_call {C : CallSpec PROP Nm Expr Val} [J'.Composable] [Persistent R]
    (hcall : ∀ E e Q, NSet.Subset T E →
      R ∗ C.spec (fun a => pwp S d C.iface ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        pwp (NSet.union S T) d J' (linked S d C.iface T R) E e Q)
    (hE : NSet.Subset T E) :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ E e Φ := by
  refine pwp_link (fun E e Φ hE => ?_) hE
  rw [CallSpec.iface_eq]
  iintro ⟨#HR, %ctx, %e₁, %h, H⟩
  obtain ⟨hctx, rfl⟩ := h
  icases persistent_entails_right (C.not_value _ _ _ _) $$ H with ⟨%hnv, H⟩
  iapply gwp_bind_guarded (J := J') ctx hnv
    (Ψ := fun v => pwp S d C.iface ⊥ E (ctx (ofVal v)) Φ)
  isplitl [H]
  · iapply hcall E e₁ _ hE
    isplitr
    · iexact HR
    · iexact H
  · iintro %v Hv
    iapply gwp_base
    iapply linked_intro hE
    isplitl []
    · iexact HR
    · iexact Hv

/-- `CallSpec.pwp_link_call` for a client at any mask `E`: the result is at the mask `E ∪ T`. -/
theorem CallSpec.pwp_link_call_mask_union {C : CallSpec PROP Nm Expr Val} [J'.Composable]
    [Persistent R]
    (hcall : ∀ E e Q, NSet.Subset T E →
      R ∗ C.spec (fun a => pwp S d C.iface ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        pwp (NSet.union S T) d J' (linked S d C.iface T R) E e Q) :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  (sep_mono_right (pwp_mask_mono (NSet.subset_union_left E T))).trans
    (CallSpec.pwp_link_call hcall (NSet.subset_union_right E T))

end linking

/-! ## An unguarded hypothesis is a constant interface

The hypothesis `r` of `gwp`, usable at once, is the constant interface `Iface.const r`: an
operation that stops the proof whatever its continuations. Both directions are `gwp_sim` with the
identity: an operation of `Iface.const r` is `r` after a masked update, which the closure
absorbs; `r` is an operation of `Iface.const r` after no step. -/

section const

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- The hypothesis usable at once is the constant interface. -/
theorem gwp_iff_pwp_const :
    gwp S d J r g E e Φ ⊣⊢ pwp S d (J ∪ Iface.const r) g E e Φ := by
  constructor
  · refine Lattice.pi_le_iff_entails.1 (gwp_sim (ρ := fun x => x) (ρ' := fun x => x)
      (F₂ := wpStep S d (J ∪ Iface.const r)) (clo₂ := wpClo S d) (r₂ := ⊥) (g₂ := g)
      wpStep_monotone wpClo_monotone (fun _ _ => Iff.rfl) (fun _ => Lattice.le_refl _) ?_ ?_
      (Lattice.le_refl _)) (E, e, Φ)
    · intro x
      refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
      refine (fupd_mono (or_elim ?_ ?_)).trans fupd_gwp
      · exact (wpPre_mono (fun ⟨_, _, _⟩ => gwp_base) _).trans wpPre_gwp
      · refine Entails.trans ?_ (iface_gwp (J := J ∪ Iface.const r))
        refine Entails.trans ?_ ((J ∪ Iface.const r).mono (fun ⟨_, _, _⟩ => gwp_base) _)
        exact or_intro_l
    · refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
      refine Entails.trans ?_ (iface_gwp (J := J ∪ Iface.const r) (r := ⊥) (g := g))
      exact or_intro_r
  · refine Lattice.pi_le_iff_entails.1 (gwp_sim (ρ := fun x => x) (ρ' := fun x => x)
      (F₂ := wpStep S d J) (clo₂ := wpClo S d) (r₂ := r) (g₂ := g)
      wpStep_monotone wpClo_monotone (fun _ _ => Iff.rfl) (fun _ => Lattice.le_refl _) ?_
      (Lattice.pi_le_iff_entails.2 fun _ => false_elim) (Lattice.le_refl _)) (E, e, Φ)
    intro x
    refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
    refine (fupd_mono (or_elim ?_ (or_elim ?_ gwp_base))).trans fupd_gwp
    · exact (wpPre_mono (fun ⟨_, _, _⟩ => gwp_base) _).trans wpPre_gwp
    · exact (J.mono (fun ⟨_, _, _⟩ => gwp_base) _).trans iface_gwp

end const

end NoStepIndex
