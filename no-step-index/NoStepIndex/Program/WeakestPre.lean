import NoStepIndex.Program.Core
import NoStepIndex.Fixpoint.Linking

/-! # Weakest preconditions

The weakest precondition of this development, `wp S d J E e Φ`: over the invariant domain `S` at
the decoder `d`, against the interface `J`, at the mask `E`, of the expression `e` with the
postcondition `Φ`. It is a greatest fixed point, with no step index and no later.

## Interfaces

An *interface* (`Iface`) is the specification of the operations that a program uses without
implementing them: the operations of the components it is linked with later, in the sense of
the interface of a module. (In a kernel, the context switch of the scheduler; for the clients
of a task queue, `put`.) Formally `J W a` reads: "the configuration `a` is at an operation of
the interface, the precondition of that operation holds, and the configurations at which the
program continues afterwards are in the family `W`". An interface is monotone in `W`. The empty
interface `∅` has no operation: a program verified against it is closed.

A step of `wp S d J` is, after a masked update, either a step of the program (the step
functional `wpPre S d` of `NoStepIndex/Program/Core.lean`) or an operation of the interface
(`wp_unfold`); `wp_coind` is coinduction. Since the family `W` of an operation is `wp S d J`
itself, a specification may hand a weakest precondition over to the component (a task for a
queue, the continuation of a parked thread for a scheduler) and that weakest precondition may
use the same operation again. This is what cannot be said with a closed weakest precondition:
over a cut of the tower, `wp S d J` fits at the rank of the cut for every interface that
preserves fitting (`fits_wp`, in `NoStepIndex/Tower/Cut.lean`), so it can be stored in an
invariant at that rank, although the code calls operations whose implementation opens that
invariant.

## Rules

* For every interface: values, masked updates, program steps (`wpPre_wp`, `wp_lift_step`,
  `wp_lift_atomic_step`, `wp_pure_step`), operations (`iface_wp`), invariants around an atomic
  expression (`wp_atomic`), weakening of the interface (`wp_mono_iface`, `wp_of_empty`), and
  total correctness (`twp_wp`).
* For a *contextual* interface (`Iface.Contextual`: no operation at a value, and an operation may
  be used under any evaluation context and with any frame): bind (`wp_bind`), and with it the
  rules of consequence and framing (`wp_strong_mono`, `wp_wand`, `wp_frame_left`). The empty
  interface is contextual, and so is the interface of a *call specification* (`CallSpec`): a
  specification of calls in the usual form, a predicate on the call and its postcondition, closed
  under evaluation contexts by `CallSpec.iface` (`wp_call` is the rule of a call).
* For the empty interface only: the rules that change the mask or the domain (`wp_mask_mono`,
  `wp_lift_domain`, `wp_mono_domain`).
* Parameterized coinduction: `pwp S d J X` is the weakest precondition in which, after a step
  or an operation, the proof may stop at the coinduction hypothesis `X` (`wp_pcoind`,
  `pwp_acc`); this is the role of Löb induction for recursive functions.

## Linking

`wp_link`: a weakest precondition against `J` over `S`, with the persistent handles `R` of the
invariants named in a disjoint set `T`, is a weakest precondition against a residual interface
`J'` over `S ∪ T` (the empty interface, when everything is linked), provided every operation of
`J` is implemented over `S ∪ T` by a parameterized weakest precondition whose coinduction
hypothesis is the linked family (`linked`): the implementation may open the invariants of `T`,
store the continuations it was given there, and continue as a weakest precondition it took out
of them. For a call specification the obligation is the usual one, without evaluation contexts:
every call satisfies its specification, for an arbitrary postcondition (`wp_link_call`).

## The closed weakest precondition

`cwp` (in `Core.lean`), the greatest fixed point of the program-step functional alone, is an
implementation detail: it is `wp` against the empty interface (`wp_empty`), adequacy is proved
for it, and the rules that hold only for the empty interface are transferred from it.

## The interface as a base hypothesis

The interface need not be built into the step functional. A weakest precondition with a *base
hypothesis* `r`, a family at which a proof may stop (`bwp`), taken at the hypothesis `J W` and
closed by an outer greatest fixed point in `W`, is `wp` (`wp_iff_gfp_bwp`). A logic whose
weakest precondition already has such a hypothesis gets the interface by that definition. -/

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

theorem empty_apply {W : NSet Nm × Expr × (Val → PROP) → PROP} {a : NSet Nm × Expr × (Val → PROP)} :
    (∅ : Iface PROP Nm Expr Val) W a = iprop(False) :=
  rfl

theorem union_apply {J₁ J₂ : Iface PROP Nm Expr Val} {W : NSet Nm × Expr × (Val → PROP) → PROP}
    {a : NSet Nm × Expr × (Val → PROP)} : (J₁ ∪ J₂) W a = iprop(J₁ W a ∨ J₂ W a) :=
  rfl

end Iface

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

/-- The weakest precondition over the domain `S` at the decoder `d`, against the interface `J`:
the greatest fixed point of `wpStep S d J`. -/
def wp (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val) (E : NSet Nm) (e : Expr)
    (Φ : Val → PROP) : PROP :=
  gfp (wpStep S d J) (E, e, Φ)

/-- The parameterized weakest precondition, with the coinduction hypothesis `X`: the greatest
fixed point of `wpStep S d J` in which every continuation, of a step or of an operation of the
interface, may be in `X` instead. -/
def pwp (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val)
    (X : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) :
    PROP :=
  gfp (fun W => wpStep S d J fun a => iprop(X a ∨ W a)) (E, e, Φ)

variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}

section wp

variable {W X : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm} {e e₁ e₂ : Expr}
  {v : Val} {Φ Ψ : Val → PROP} {R : PROP}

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
/-- `wp` unfolds to one step: a masked update, then a step of the program or an operation of
the interface, continuing in `wp`. -/
theorem wp_unfold :
    wp S d J E e Φ ⊣⊢ fupd S d E E
      iprop(wpPre S d (fun a => wp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ∨
        J (fun a => wp S d J a.1 a.2.1 a.2.2) (E, e, Φ)) :=
  gfp_unfold wpStep_mono _

omit [BIAffine PROP] in
/-- Coinduction: a family that is closed under one step is below `wp`. -/
theorem wp_coind (h : ∀ a, X a ⊢ wpStep S d J X a) : X (E, e, Φ) ⊢ wp S d J E e Φ :=
  gfp_coind h _

omit [BIAffine PROP] in
/-- Strong coinduction: the candidate may fall back on `wp` itself. -/
theorem wp_coind_strong
    (h : ∀ a, X a ⊢ wpStep S d J (fun a => iprop(X a ∨ wp S d J a.1 a.2.1 a.2.2)) a) :
    X (E, e, Φ) ⊢ wp S d J E e Φ :=
  gfp_coind_strong wpStep_mono h _

omit [BIAffine PROP] in
/-- A step of the program into `wp` is in `wp`. -/
theorem wpPre_wp :
    wpPre S d (fun a => wp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ wp S d J E e Φ :=
  (or_intro_l.trans fupd_intro).trans wp_unfold.2

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in `wp` is in `wp`. -/
theorem iface_wp :
    J (fun a => wp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ wp S d J E e Φ :=
  (or_intro_r.trans fupd_intro).trans wp_unfold.2

omit [BIAffine PROP] in
/-- A masked update with an unchanged mask is absorbed by `wp`. -/
theorem fupd_wp : fupd S d E E (wp S d J E e Φ) ⊢ wp S d J E e Φ :=
  ((fupd_mono wp_unfold.1).trans fupd_trans).trans wp_unfold.2

omit [BIAffine PROP] in
/-- A value whose postcondition holds after a masked update satisfies `wp`. -/
theorem wp_value_fupd : fupd S d E E (Φ v) ⊢ wp S d J E (ofVal v : Expr) Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).2.trans wpPre_wp

omit [BIAffine PROP] in
/-- A value satisfies `wp` of a postcondition that holds of it. -/
theorem wp_value : Φ v ⊢ wp S d J E (ofVal v : Expr) Φ :=
  fupd_intro.trans wp_value_fupd

omit [BIAffine PROP] in
/-- The non-value case of a step of the program, as an introduction rule. -/
theorem wp_lift_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ wp S d J E e₂ Φ ∗
          [∗list] ef ∈ efs, wp S d J S ef forkPost))) ⊢ wp S d J E e Φ :=
  wpPre_fp_fold_none (W := fun a => wp S d J a.1 a.2.1 a.2.2) (fun _ => wpPre_wp) h

/-- A step into a value, with the masks unchanged. -/
theorem wp_lift_atomic_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E E
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d E E iprop(stateInterp σ₂ ∗ (∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
          [∗list] ef ∈ efs, wp S d J S ef forkPost))) ⊢ wp S d J E e Φ :=
  wpPre_fp_lift_atomic_step (W := fun a => wp S d J a.1 a.2.1 a.2.2) (fun _ => wpPre_wp) h

/-- A pure, deterministic step that forks no thread. -/
theorem wp_lift_pure_det_step [Inhabited State] (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd S d E E (wp S d J E e₂ Φ) ⊢ wp S d J E e₁ Φ :=
  wpPre_fp_lift_pure_det_step (W := fun a => wp S d J a.1 a.2.1 a.2.2) (fun _ => wpPre_wp)
    hsafe hdet

/-- A pure step. -/
theorem wp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    wp S d J E e₂ Φ ⊢ wp S d J E e₁ Φ :=
  wpPre_fp_pure_step (W := fun a => wp S d J a.1 a.2.1 a.2.2) (fun _ => wpPre_wp) hpure

/-- A sequence of pure steps, as given by an instance of `PureExec`. -/
theorem wp_pure_exec [Inhabited State] {φ : Prop} {n : Nat} [h : PureExec φ n e₁ e₂] (hφ : φ) :
    wp S d J E e₂ Φ ⊢ wp S d J E e₁ Φ :=
  wpPre_fp_pure_steps (W := fun a => wp S d J a.1 a.2.1 a.2.2) (fun _ => wpPre_wp)
    (h.pureExec hφ)

omit [BIAffine PROP] in
/-- Monotonicity in the interface: an interface that entails another, pointwise, gives a
weaker weakest precondition. -/
theorem wp_mono_iface {J' : Iface PROP Nm Expr Val} (h : ∀ W a, J W a ⊢ J' W a) :
    wp S d J E e Φ ⊢ wp S d J' E e Φ :=
  gfp_mono wpStep_mono (fun W ⟨_, _, _⟩ => fupd_mono (or_mono .rfl (h W _))) _

omit [BIAffine PROP] in
/-- A closed weakest precondition is a weakest precondition against any interface. -/
theorem cwp_wp : cwp S d E e Φ ⊢ wp S d J E e Φ :=
  wp_coind (X := fun a => cwp S d a.1 a.2.1 a.2.2) fun ⟨_, _, _⟩ =>
    cwp_unfold.1.trans (or_intro_l.trans fupd_intro)

/-- Against the empty interface, the weakest precondition is the closed one. -/
theorem wp_empty : wp S d ∅ E e Φ ⊣⊢ cwp S d E e Φ := by
  refine ⟨?_, cwp_wp⟩
  exact cwp_coind (X := fun a => wp S d ∅ a.1 a.2.1 a.2.2)
    fun ⟨_, _, _⟩ => wp_unfold.1.trans
      ((fupd_mono (or_elim .rfl false_elim)).trans fupd_wpPre)

/-- A weakest precondition against the empty interface is one against any interface. -/
theorem wp_of_empty : wp S d ∅ E e Φ ⊢ wp S d J E e Φ :=
  wp_empty.1.trans cwp_wp

omit [BIAffine PROP] in
/-- Total correctness gives the weakest precondition against any interface. -/
theorem twp_wp : twp S d E e Φ ⊢ wp S d J E e Φ :=
  twp_cwp.trans cwp_wp

/-- For an atomic expression the masks may change around it: the invariants are opened before
its step and closed after it. The step is a step of the program, so inside the weakest
precondition is against the empty interface. -/
theorem wp_atomic [Atomic (State := State) .WeaklyAtomic e] :
    fupd S d E₁ E₂ (wp S d ∅ E₂ e (fun v => fupd S d E₂ E₁ (Φ v))) ⊢ wp S d J E₁ e Φ :=
  (fupd_mono wp_empty.1).trans (cwp_atomic.trans cwp_wp)

end wp

/-! ### Proof-mode instances for `wp` -/

section wpProofMode

variable {E E₁ E₂ : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- `imod` on a masked update with an unchanged mask in a `wp` goal. -/
instance (priority := high) elimModal_fupd_wp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false (fupd S d E E P) P (wp S d J E e Φ) (wp S d J E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_wp

/-- `imod` on a basic update in a `wp` goal. -/
instance elimModal_bupd_wp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false iprop(|==> P) P (wp S d J E e Φ) (wp S d J E e Φ) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_wp

/-- `imod` on a mask-changing update in a `wp` goal at an atomic expression: the goal becomes
the weakest precondition against the empty interface at the inner mask. -/
instance elimModal_fupd_wp_atomic (p : Bool) (io : InOut) (P : PROP) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (fupd S d E₁ E₂ P) P
      (wp S d J E₁ e Φ) (wp S d ∅ E₂ e fun v => fupd S d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans (by haveI := h; exact wp_atomic)

/-- `ihave`/`ispecialize` with a `>` pattern in a `wp` goal. -/
instance addModal_fupd_wp (P : PROP) : AddModal (fupd S d E E P) P (wp S d J E e Φ) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_wp

end wpProofMode

/-! ## Parameterized coinduction -/

section pwp

variable {X Y : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {v : Val}
  {Φ : Val → PROP}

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
/-- Coinduction for `pwp`, in the strong form: a family `Y` whose configurations continue into
`X`, `Y` or `pwp` is below `pwp`. -/
theorem pwp_coind
    (h : ∀ a, Y a ⊢
      wpStep S d J (fun a => iprop(X a ∨ (Y a ∨ pwp S d J X a.1 a.2.1 a.2.2))) a) :
    Y (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  gfp_coind_strong pwpStep_mono h _

omit [BIAffine PROP] in
/-- Accumulation: if every configuration of `X` satisfies `pwp S d J X`, every configuration of
`X` satisfies `wp`. -/
theorem wp_pcoind (h : ∀ a, X a ⊢ pwp S d J X a.1 a.2.1 a.2.2) :
    X (E, e, Φ) ⊢ wp S d J E e Φ :=
  or_intro_l.trans <| wp_coind (X := fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2))
    fun a => or_elim ((h a).trans pwp_unfold.1) pwp_unfold.1

omit [BIAffine PROP] in
/-- `wp` is a parameterized weakest precondition for every hypothesis `X`. -/
theorem wp_pwp : wp S d J E e Φ ⊢ pwp S d J X E e Φ :=
  gfp_mono wpStep_mono (fun _ a => wpStep_mono (fun _ => or_intro_r) a) _

omit [BIAffine PROP] in
/-- `pwp` with `wp` itself as the coinduction hypothesis is `wp`. -/
theorem pwp_wp :
    pwp S d J (fun a => wp S d J a.1 a.2.1 a.2.2) E e Φ ⊢ wp S d J E e Φ :=
  wp_coind_strong
    (X := fun a => pwp S d J (fun a => wp S d J a.1 a.2.1 a.2.2) a.1 a.2.1 a.2.2)
    (fun ⟨_, _, _⟩ => pwp_unfold.1.trans (wpStep_mono (fun _ => or_symm) _))

omit [BIAffine PROP] in
/-- A closed parameterized weakest precondition is one against any interface. -/
theorem cpwp_pwp : cpwp S d X E e Φ ⊢ pwp S d J X E e Φ :=
  gfp_mono cpwpPre_mono (fun _ ⟨_, _, _⟩ => or_intro_l.trans fupd_intro) _

omit [BIAffine PROP] in
/-- A step of the program into `X` or `pwp` is in `pwp`. -/
theorem wpPre_pwp :
    wpPre S d (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ⊢
      pwp S d J X E e Φ :=
  (or_intro_l.trans fupd_intro).trans pwp_unfold.2

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in `X` or `pwp` is in `pwp`. -/
theorem iface_pwp :
    J (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (or_intro_r.trans fupd_intro).trans pwp_unfold.2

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

end pwp

/-! ### Proof-mode instances for `pwp` -/

section pwpProofMode

variable {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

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

end pwpProofMode

/-! ## Contextual interfaces: bind, consequence, framing -/

/-- Evaluation contexts compose. -/
theorem context_comp {K₁ K₂ : Expr → Expr} (h₁ : Context K₁) (h₂ : Context K₂) :
    Context (fun e => K₁ (K₂ e)) where
  toVal_eq_none_fill h := h₁.toVal_eq_none_fill (h₂.toVal_eq_none_fill h)
  primStep_fill h := h₁.primStep_fill (h₂.primStep_fill h)
  primStep_fill_inv h hstep := by
    obtain ⟨e₂, rfl, hstep₂⟩ := h₁.primStep_fill_inv (h₂.toVal_eq_none_fill h) hstep
    obtain ⟨e₃, rfl, hstep₃⟩ := h₂.primStep_fill_inv h hstep₂
    exact ⟨e₃, rfl, hstep₃⟩

/-- A *contextual* interface: it has no operation at a value, and an operation may be used under
any evaluation context `ctx` and with any frame `F`: the continuations of the operation that
are continuations of the calling thread (at the mask and with the postcondition of the caller)
may instead run under `ctx`, with another postcondition, and carry `F`. The interface of a call
specification (`CallSpec.iface`) is contextual; so is the empty interface. Bind and the rules of
consequence hold for contextual interfaces. -/
class Iface.Contextual (J : Iface PROP Nm Expr Val) : Prop where
  /-- No operation at a value. -/
  not_value : ∀ (W : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (v : Val)
    (Φ : Val → PROP), J W (E, ofVal v, Φ) ⊢ False
  /-- An operation under an evaluation context, with a frame. -/
  ctx_frame : ∀ (ctx : Expr → Expr) [Context ctx] (F : PROP)
    (W : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Ψ Φ : Val → PROP),
    J W (E, e, Ψ) ∗ F ⊢
      J (fun a => iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗ W (E, e', Ψ) ∗ F) ∨ W a)) (E, ctx e, Φ)

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The empty interface is contextual. -/
instance Iface.contextual_empty : (∅ : Iface PROP Nm Expr Val).Contextual where
  not_value _ _ _ _ := .rfl
  ctx_frame _ _ _ _ _ _ _ _ := wand_elim false_elim

section contextual

variable [J.Contextual] {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {v : Val} {Φ Ψ : Val → PROP} {R : PROP}

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- A contextual interface has no operation at a value. -/
theorem iface_not_value {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    J W (E, ofVal v, Φ) ⊢ False :=
  Iface.Contextual.not_value W E v Φ

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- An operation of a contextual interface under an evaluation context, with a frame. -/
theorem iface_ctx_frame (ctx : Expr → Expr) [Context ctx] {F : PROP}
    {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    J W (E, e, Ψ) ∗ F ⊢
      J (fun a => iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗ W (E, e', Ψ) ∗ F) ∨ W a)) (E, ctx e, Φ) :=
  Iface.Contextual.ctx_frame State Obs ctx F W E e Ψ Φ

omit [BIAffine PROP] in
/-- A value satisfies `wp` against a contextual interface only if its postcondition holds after
a masked update. -/
theorem wp_value_inv : wp S d J E (ofVal v : Expr) Φ ⊢ fupd S d E E (Φ v) := by
  refine wp_unfold.1.trans ((fupd_mono (or_elim ?_ ?_)).trans fupd_trans)
  · exact (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).1
  · exact iface_not_value.trans false_elim

/-- Bind, with the continuation as a frame: an expression in an evaluation context satisfies
`wp` if the expression satisfies `wp` with a postcondition from which the context continues. -/
theorem wp_bind_wand (ctx : Expr → Expr) [Context ctx] :
    wp S d J E e Ψ ∗ (∀ v, Ψ v -∗ wp S d J E (ctx (ofVal v)) Φ) ⊢ wp S d J E (ctx e) Φ := by
  refine Entails.trans ?_ (wp_coind_strong (X := fun a => iprop(∃ e Ψ, ⌜a.2.1 = ctx e⌝ ∗
    wp S d J a.1 e Ψ ∗ ∀ v, Ψ v -∗ wp S d J a.1 (ctx (ofVal v)) a.2.2)) ?_)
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
  icases wp_unfold.1 $$ Hwp with Hwp
  imod Hwp
  icases Hwp with (Hwp | HJ)
  · cases h : toVal e with
    | some v =>
      obtain rfl := coe_of_toVal_eq_some h
      rw [wpPre_of_toVal_some h]
      imod Hwp
      ihave Hwp := HK $$ %v Hwp
      icases wp_unfold.1 $$ Hwp with Hwp
      imod Hwp
      imodintro
      icases Hwp with (Hwp | HJ)
      · ileft
        iapply wpPre_mono (fun _ => or_intro_r)
        iexact Hwp
      · iright
        iapply J.mono (fun _ => or_intro_r)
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
      · ileft
        iexists e₂, Ψ
        isplitr
        · ipureintro; rfl
        isplitl [Hwp]
        · iexact Hwp
        · iexact HK
      · iapply bigSepL_or_intro_r
        iexact Hefs
  · imodintro
    iright
    have hW : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗ wp S d J E e' Ψ ∗
          ∀ v, Ψ v -∗ wp S d J E (ctx (ofVal v)) Φ) ∨ wp S d J a.1 a.2.1 a.2.2) ⊢
        iprop((∃ e Ψ, ⌜a.2.1 = ctx e⌝ ∗ wp S d J a.1 e Ψ ∗
          ∀ v, Ψ v -∗ wp S d J a.1 (ctx (ofVal v)) a.2.2) ∨ wp S d J a.1 a.2.1 a.2.2) := by
      intro a
      refine or_mono ?_ .rfl
      iintro ⟨%e', %ha, Hwp, HK⟩
      subst ha
      iexists e', Ψ
      isplitr
      · ipureintro; rfl
      isplitl [Hwp]
      · iexact Hwp
      · iexact HK
    iapply J.mono hW
    iapply iface_ctx_frame (J := J) ctx (W := fun a => wp S d J a.1 a.2.1 a.2.2) (Ψ := Ψ)
      (F := iprop(∀ v, Ψ v -∗ wp S d J E (ctx (ofVal v)) Φ))
    isplitl [HJ]
    · iexact HJ
    · iexact HK

/-- Bind: the weakest precondition of an expression in an evaluation context, from that of the
expression with the context's weakest precondition as its postcondition. -/
theorem wp_bind (ctx : Expr → Expr) [Context ctx] :
    wp S d J E e (fun v => wp S d J E (ctx (ofVal v)) Φ) ⊢ wp S d J E (ctx e) Φ := by
  refine Entails.trans ?_ (wp_bind_wand (Ψ := fun v => wp S d J E (ctx (ofVal v)) Φ) ctx)
  iintro H
  isplitl [H]
  · iexact H
  · iintro %v H
    iexact H

/-- Consequence: the postcondition is weakened through a masked update. -/
theorem wp_strong_mono :
    wp S d J E e Φ ∗ (∀ v, Φ v -∗ fupd S d E E (Ψ v)) ⊢ wp S d J E e Ψ := by
  have h := wp_bind_wand (S := S) (d := d) (J := J) (E := E) (Ψ := Φ) (Φ := Ψ) (e := e) id
  simp only [id_eq] at h
  refine Entails.trans ?_ h
  iintro ⟨H, HΦ⟩
  isplitl [H]
  · iexact H
  · iintro %v Hv
    iapply wp_value_fupd
    iapply HΦ
    iexact Hv

/-- Monotonicity in the postcondition. -/
theorem wp_mono (h : ∀ v, Φ v ⊢ Ψ v) : wp S d J E e Φ ⊢ wp S d J E e Ψ := by
  refine Entails.trans ?_ (wp_strong_mono (Φ := Φ))
  iintro H
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iapply h v
    iexact Hv

/-- A masked update in the postcondition is absorbed. -/
theorem wp_fupd : wp S d J E e (fun v => fupd S d E E (Φ v)) ⊢ wp S d J E e Φ := by
  refine Entails.trans ?_ (wp_strong_mono (Φ := fun v => fupd S d E E (Φ v)))
  iintro H
  isplitl [H]
  · iexact H
  · iintro %v Hv
    iexact Hv

/-- The wand rule. -/
theorem wp_wand : wp S d J E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ wp S d J E e Ψ := by
  refine Entails.trans ?_ (wp_strong_mono (Φ := Φ))
  iintro ⟨H, HΦ⟩
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iapply HΦ
    iexact Hv

/-- Framing on the left. -/
theorem wp_frame_left : R ∗ wp S d J E e Φ ⊢ wp S d J E e fun v => iprop(R ∗ Φ v) := by
  refine Entails.trans ?_ (wp_wand (Φ := Φ))
  iintro ⟨HR, H⟩
  isplitl [H]
  · iexact H
  · iintro %v Hv
    isplitl [HR]
    · iexact HR
    · iexact Hv

/-- Framing on the right. -/
theorem wp_frame_right : wp S d J E e Φ ∗ R ⊢ wp S d J E e fun v => iprop(Φ v ∗ R) := by
  refine Entails.trans ?_ (wp_wand (Φ := Φ))
  iintro ⟨H, HR⟩
  isplitl [H]
  · iexact H
  · iintro %v Hv
    isplitl [Hv]
    · iexact Hv
    · iexact HR

/-- Bind for `pwp`, with the continuation as a frame: the expression in the evaluation context
satisfies `wp`, and the context continues in `pwp`. (The hypothesis `X` is reached in the
context, once the inner expression is a value.) -/
theorem pwp_bind_wand (ctx : Expr → Expr) [Context ctx] :
    wp S d J E e Ψ ∗ (∀ v, Ψ v -∗ pwp S d J X E (ctx (ofVal v)) Φ) ⊢
      pwp S d J X E (ctx e) Φ := by
  refine Entails.trans ?_ (pwp_coind (Y := fun a => iprop(∃ e Ψ, ⌜a.2.1 = ctx e⌝ ∗
    wp S d J a.1 e Ψ ∗ ∀ v, Ψ v -∗ pwp S d J X a.1 (ctx (ofVal v)) a.2.2)) ?_)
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
  icases wp_unfold.1 $$ Hwp with Hwp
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
      · iapply bigSepL_mono (fun _ => (wp_pwp (X := X)).trans (or_intro_r.trans or_intro_r))
        iexact Hefs
  · imodintro
    iright
    have hW : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗ wp S d J E e' Ψ ∗
          ∀ v, Ψ v -∗ pwp S d J X E (ctx (ofVal v)) Φ) ∨ wp S d J a.1 a.2.1 a.2.2) ⊢
        iprop(X a ∨ ((∃ e Ψ, ⌜a.2.1 = ctx e⌝ ∗ wp S d J a.1 e Ψ ∗
          ∀ v, Ψ v -∗ pwp S d J X a.1 (ctx (ofVal v)) a.2.2) ∨
            pwp S d J X a.1 a.2.1 a.2.2)) := by
      intro a
      refine or_elim ?_ (wp_pwp.trans (or_intro_r.trans or_intro_r))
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
    iapply iface_ctx_frame (J := J) ctx (W := fun a => wp S d J a.1 a.2.1 a.2.2) (Ψ := Ψ)
      (F := iprop(∀ v, Ψ v -∗ pwp S d J X E (ctx (ofVal v)) Φ))
    isplitl [HJ]
    · iexact HJ
    · iexact HK

/-- Bind for `pwp`, with a `wp` inside. -/
theorem pwp_bind (ctx : Expr → Expr) [Context ctx] :
    wp S d J E e (fun v => pwp S d J X E (ctx (ofVal v)) Φ) ⊢ pwp S d J X E (ctx e) Φ := by
  refine Entails.trans ?_ (pwp_bind_wand (Ψ := fun v => pwp S d J X E (ctx (ofVal v)) Φ) ctx)
  iintro H
  isplitl [H]
  · iexact H
  · iintro %v H
    iexact H

/-- Bind for `pwp`, with a `pwp` inside, for a coinduction hypothesis that is closed under the
evaluation context: the expression `e`, which is not a value, satisfies `pwp` with a
postcondition `Ψ` from which the context is in `X`; a configuration of `X` with the
postcondition `Ψ` gives one under the context (`hX`), and `X` absorbs masked updates (`hXf`).
The inner proof may stop at `X` at any point of `e`, and at the return of `e`. This is the rule
by which the implementation of a call is linked under the evaluation context of its caller. -/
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
    icases pwp_unfold.1 $$ Hwp with Hwp
    imod Hwp
    icases Hwp with (Hwp | HJ)
    · rw [wpPre_of_toVal_some (toVal_coe v)]
      imod Hwp
      imodintro
      iapply HK
      iexact Hwp
    · icases iface_not_value $$ HJ with %hf
      exact hf.elim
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

end contextual

/-! ## Rules for the empty interface only

An operation of an interface need not be possible at a larger mask or over a larger domain, so
the rules that change the mask or the domain are stated for the empty interface; they are those
of the closed weakest precondition. -/

section empty

variable {E E₁ E₂ : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- The mask may grow. -/
theorem wp_mask_mono (hE : NSet.Subset E₁ E₂) : wp S d ∅ E₁ e Φ ⊢ wp S d ∅ E₂ e Φ :=
  wp_empty.1.trans ((cwp_mask_mono hE).trans wp_empty.2)

/-- Reuse over a larger domain (note 1, §5): a weakest precondition over the domain `S` is one
over any disjoint enlargement `S ∪ T`, with any mask `F` disjoint from `E` framed. Forked threads
go from the mask `S` to the mask `S ∪ T`. -/
theorem wp_lift_domain {T F : NSet Nm} (hST : NSet.Disjoint S T) (hEF : NSet.Disjoint E F) :
    wp S d ∅ E e Φ ⊢ wp (NSet.union S T) d ∅ (NSet.union E F) e Φ :=
  wp_empty.1.trans ((cwp_lift_domain hST hEF).trans wp_empty.2)

/-- Reuse over a larger domain, with masks inside the domains. -/
theorem wp_lift_domain_of_subset {T F : NSet Nm} (hST : NSet.Disjoint S T)
    (hES : NSet.Subset E S) (hFT : NSet.Subset F T) :
    wp S d ∅ E e Φ ⊢ wp (NSet.union S T) d ∅ (NSet.union E F) e Φ :=
  wp_empty.1.trans ((cwp_lift_domain_of_subset hST hES hFT).trans wp_empty.2)

/-- Reuse over a larger domain with the mask unchanged. -/
theorem wp_lift_domain_mask {T : NSet Nm} (hST : NSet.Disjoint S T) :
    wp S d ∅ E e Φ ⊢ wp (NSet.union S T) d ∅ E e Φ :=
  wp_empty.1.trans ((cwp_lift_domain_mask hST).trans wp_empty.2)

variable {S' : NSet Nm} in
/-- A weakest precondition over a domain is one over any larger domain. -/
theorem wp_mono_domain (h : NSet.Subset S S') : wp S d ∅ E e Φ ⊢ wp S' d ∅ E e Φ :=
  wp_empty.1.trans ((cwp_mono_domain h).trans wp_empty.2)

end empty

/-! ## Linking an interface to its implementation over a larger domain -/

/-- Two sets disjoint from `T` with the same union with `T` are equal. -/
theorem NSet.union_right_cancel {E₁ E₂ T : NSet Nm} (h₁ : NSet.Disjoint E₁ T)
    (h₂ : NSet.Disjoint E₂ T) (h : NSet.union E₁ T = NSet.union E₂ T) : E₁ = E₂ := by
  funext k
  refine propext ⟨fun hk => ?_, fun hk => ?_⟩
  · have : NSet.union E₂ T k := h ▸ (Or.inl hk : NSet.union E₁ T k)
    exact this.elim id fun ht => (h₁ k hk ht).elim
  · have : NSet.union E₁ T k := h ▸ (Or.inl hk : NSet.union E₂ T k)
    exact this.elim id fun ht => (h₂ k hk ht).elim

section linking

variable {J' : Iface PROP Nm Expr Val} {T : NSet Nm} {R : PROP} {E E' : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- The linked family, the coinduction hypothesis of linking: a configuration whose mask is
`E ∪ T`, for a mask `E` disjoint from the added names `T`, with the handles `R` of the
invariants named in `T` and the weakest precondition against the interface `J` over `S` at the
mask `E`. -/
def linked (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val) (T : NSet Nm) (R : PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP := fun a =>
  iprop(∃ E, ⌜a.1 = NSet.union E T ∧ NSet.Disjoint E T⌝ ∗ R ∗ wp S d J E a.2.1 a.2.2)

omit [BIAffine PROP] in
/-- The linked family at a configuration. -/
theorem linked_eq : linked S d J T R (E', e, Φ) =
    iprop(∃ E, ⌜E' = NSet.union E T ∧ NSet.Disjoint E T⌝ ∗ R ∗ wp S d J E e Φ) :=
  rfl

omit [BIAffine PROP] in
/-- The handles and a weakest precondition against the interface at a mask `E` disjoint from
`T` are in the linked family at the mask `E ∪ T`. -/
theorem linked_intro (hE : NSet.Disjoint E T) :
    R ∗ wp S d J E e Φ ⊢ linked S d J T R (NSet.union E T, e, Φ) := by
  rw [linked_eq]
  iintro ⟨HR, H⟩
  iexists E
  isplitr
  · ipureintro; exact ⟨rfl, hE⟩
  isplitl [HR]
  · iexact HR
  · iexact H

/-- The linked family at the mask `E ∪ T`, for `E` disjoint from `T`, is the handles and the
weakest precondition at the mask `E`. -/
theorem linked_elim (hE : NSet.Disjoint E T) :
    linked S d J T R (NSet.union E T, e, Φ) ⊢ R ∗ wp S d J E e Φ := by
  rw [linked_eq]
  iintro ⟨%E₁, %hE₁, H⟩
  obtain rfl := NSet.union_right_cancel hE hE₁.2 hE₁.1
  iexact H

omit [BIUpdate PROP] in
/-- A persistent proposition distributes over a big separating conjunction. -/
theorem sep_bigSepL_of_persistent [Persistent R] {A : Type _} {l : List A} {Ψ : A → PROP} :
    R ∗ ([∗list] x ∈ l, Ψ x) ⊢ [∗list] x ∈ l, iprop(R ∗ Ψ x) :=
  (sep_mono_left (intuitionistically_of_intuitionistic.2.trans
    (bigSepL_intro fun _ _ _ => intuitionistically_elim))).trans bigSepL_sep_eqv.2

/-- The step case of linking: a step of the program over `S` into weakest preconditions against
`J`, with the handles, is a parameterized weakest precondition over `S ∪ T`, against any
interface, with the linked family as its hypothesis, at the mask `E ∪ T`. The reduct and every
forked thread receive the handles; forked threads go from the mask `S` to the mask `S ∪ T`. -/
theorem wpPre_linked [Persistent R] (hST : NSet.Disjoint S T) (hE : NSet.Disjoint E T) :
    R ∗ wpPre S d (fun a => wp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
      pwp (NSet.union S T) d J' (linked S d J T R) (NSet.union E T) e Φ := by
  refine Entails.trans ?_ (wpPre_pwp_coind (S := NSet.union S T) (X := linked S d J T R))
  have hforks : ∀ efs : List Expr, R ∗ ([∗list] ef ∈ efs, wp S d J S ef forkPost) ⊢
      [∗list] ef ∈ efs, linked S d J T R (NSet.union S T, ef, forkPost) := fun _ =>
    sep_bigSepL_of_persistent.trans (bigSepL_mono fun _ => linked_intro hST)
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    iintro ⟨-, H⟩
    iapply fupd_lift (T := T) hST hE
    iexact H
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h]
    iintro ⟨#HR, H⟩ %σ HSI
    ihave H := H $$ HSI
    imod fupd_lift_eq (T := T) hST hE rfl (NSet.empty_union T) $$ H with ⟨%hred, H⟩
    imod fupd_mask_subseteq (S := NSet.union S T) (d := d) (NSet.empty_subset T) with Hclose
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    imod Hclose
    ihave H := H $$ %obs %e₂ %σ₂ %efs %hstep
    imod fupd_lift_eq (T := T) hST (NSet.disjoint_empty_left T) (NSet.empty_union T) rfl $$ H
      with ⟨HSI, H, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H]
    · iapply linked_intro hE
      isplitr
      · iexact HR
      · iexact H
    · iapply hforks
      isplitr
      · iexact HR
      · iexact Hefs

/-- Linking, with the coinduction hypothesis under a masked update: as `wp_link`, where the
implementation of an operation may stop at the linked family after a masked update. -/
theorem wp_link_fupd [Persistent R] (hST : NSet.Disjoint S T)
    (hlink : ∀ E e Φ, NSet.Disjoint E T →
      R ∗ J (fun a => wp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union S T) d J'
          (fun a => fupd (NSet.union S T) d a.1 a.1 (linked S d J T R a)) (NSet.union E T) e Φ)
    (hE : NSet.Disjoint E T) :
    R ∗ wp S d J E e Φ ⊢ wp (NSet.union S T) d J' (NSet.union E T) e Φ := by
  have key : ∀ E e Φ, NSet.Disjoint E T → R ∗ wp S d J E e Φ ⊢
      pwp (NSet.union S T) d J'
        (fun a => fupd (NSet.union S T) d a.1 a.1 (linked S d J T R a)) (NSet.union E T) e Φ :=
    fun E e Φ hE =>
      (sep_mono_right (wp_unfold.1.trans (fupd_lift (T := T) hST hE))).trans <|
        fupd_frame_left.trans <| (fupd_mono <| sep_or_left.1.trans <|
          or_elim ((wpPre_linked hST hE).trans (pwp_mono_hyp fun _ => fupd_intro))
            (hlink E e Φ hE)).trans fupd_pwp
  refine (linked_intro hE).trans (fupd_intro.trans
    (wp_pcoind (X := fun a => fupd (NSet.union S T) d a.1 a.1 (linked S d J T R a)) ?_))
  rintro ⟨E', e, Φ⟩
  refine Entails.trans ?_ fupd_pwp
  refine fupd_mono ?_
  rw [linked_eq]
  iintro ⟨%E, %hE', H⟩
  obtain ⟨rfl, hE⟩ := hE'
  iapply key E e Φ hE
  iexact H

/-- Linking: a weakest precondition against the interface `J` over the domain `S`, with the
handles `R` of the invariants named in a disjoint set `T`, is a weakest precondition against the
residual interface `J'` over `S ∪ T` at the mask `E ∪ T`, provided every operation of `J` is
implemented over `S ∪ T` by a parameterized weakest precondition against `J'` whose coinduction
hypothesis is the linked family (`hlink`). The implementation may open the invariants named in
`T`, for instance to store a continuation in `W` and to resume a stored one. With `J' = ∅` the
result is a closed program. -/
theorem wp_link [Persistent R] (hST : NSet.Disjoint S T)
    (hlink : ∀ E e Φ, NSet.Disjoint E T →
      R ∗ J (fun a => wp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union S T) d J' (linked S d J T R) (NSet.union E T) e Φ)
    (hE : NSet.Disjoint E T) :
    R ∗ wp S d J E e Φ ⊢ wp (NSet.union S T) d J' (NSet.union E T) e Φ :=
  wp_link_fupd hST (fun E e Φ hE => (hlink E e Φ hE).trans (pwp_mono_hyp fun _ => fupd_intro)) hE

end linking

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
/-- The interface of a call specification is contextual. -/
instance contextual_iface (C : CallSpec PROP Nm Expr Val) : C.iface.Contextual where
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
satisfies `wp` against the interface of the specification. -/
theorem wp_call :
    C.spec (fun a => wp S d C.iface a.1 a.2.1 a.2.2) E e Φ ⊢ wp S d C.iface E e Φ :=
  (C.mono_post fun _ => wp_value).trans <|
    (iface_intro (W := fun a => wp S d C.iface a.1 a.2.1 a.2.2)).trans iface_wp

omit [BIAffine PROP] in
/-- The rule of a call, in `pwp`: the weakest preconditions that the specification mentions may
be the coinduction hypothesis. -/
theorem pwp_call {X : NSet Nm × Expr × (Val → PROP) → PROP} :
    C.spec (fun a => iprop(X a ∨ pwp S d C.iface X a.1 a.2.1 a.2.2)) E e Φ ⊢
      pwp S d C.iface X E e Φ :=
  (C.mono_post fun _ => pwp_value.trans or_intro_r).trans <|
    (iface_intro (W := fun a => iprop(X a ∨ pwp S d C.iface X a.1 a.2.1 a.2.2))).trans iface_pwp

/-- Linking a call specification: a weakest precondition against the interface of the call
specification `C` over `S`, with the handles `R` of the invariants named in a disjoint set `T`,
is a weakest precondition against a contextual residual interface `J'` over `S ∪ T`, provided
every call satisfies its specification over `S ∪ T`, for an arbitrary postcondition `Q`
(`hcall`): as a parameterized weakest precondition whose coinduction hypothesis is the linked
family, so that the implementation may continue as a weakest precondition against `C.iface` that
it holds (a callback), in tail position. The evaluation context of the call does not appear. -/
theorem wp_link_call {J' : Iface PROP Nm Expr Val} [J'.Contextual] {T : NSet Nm} {R : PROP}
    [Persistent R] (hST : NSet.Disjoint S T)
    (hcall : ∀ E e Q, NSet.Disjoint E T →
      R ∗ C.spec (fun a => wp S d C.iface a.1 a.2.1 a.2.2) E e Q ⊢
        pwp (NSet.union S T) d J' (linked S d C.iface T R) (NSet.union E T) e Q)
    (hE : NSet.Disjoint E T) :
    R ∗ wp S d C.iface E e Φ ⊢ wp (NSet.union S T) d J' (NSet.union E T) e Φ := by
  refine wp_link_fupd hST (fun E e Φ hE => ?_) hE
  rw [iface_eq]
  iintro ⟨#HR, %ctx, %e₁, %h, H⟩
  obtain ⟨hctx, rfl⟩ := h
  icases persistent_entails_right (C.not_value _ _ _ _) $$ H with ⟨%hnv, H⟩
  have hX : ∀ e', fupd (NSet.union S T) d (NSet.union E T) (NSet.union E T)
        (linked S d C.iface T R (NSet.union E T, e', fun v => wp S d C.iface E (ctx (ofVal v)) Φ)) ⊢
      fupd (NSet.union S T) d (NSet.union E T) (NSet.union E T)
        (linked S d C.iface T R (NSet.union E T, ctx e', Φ)) := fun e' =>
    fupd_mono ((linked_elim hE).trans ((sep_mono_right (wp_bind ctx)).trans (linked_intro hE)))
  iapply pwp_bind_pwp (J := J') (E := NSet.union E T)
    (X := fun a => fupd (NSet.union S T) d a.1 a.1 (linked S d C.iface T R a))
    (Ψ := fun v => wp S d C.iface E (ctx (ofVal v)) Φ) ctx hnv hX (fun _ => fupd_trans)
  isplitl [H]
  · iapply pwp_mono_hyp (fun _ => fupd_intro)
    iapply hcall E e₁ _ hE
    isplitr
    · iexact HR
    · iexact H
  · iintro %v Hv
    imodintro
    iapply linked_intro hE
    isplitr
    · iexact HR
    · iexact Hv

end CallSpec

/-! ## The interface as a base hypothesis -/

section base

variable {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- The weakest precondition with a *base hypothesis* `r`, a family at which a proof may stop:
the greatest fixed point of the program-step functional with the disjunct `r`. -/
def bwp (S : NSet Nm) (d : K → PROP) (r : NSet Nm × Expr × (Val → PROP) → PROP)
    (E : NSet Nm) (e : Expr) (Φ : Val → PROP) : PROP :=
  wp S d (Iface.const r) E e Φ

omit [BIAffine PROP] in
/-- The interface as a base hypothesis: `wp` is the greatest fixed point, in the family `W` of
the continuations of the operations, of the weakest precondition with the base hypothesis
`J W`. -/
theorem wp_iff_gfp_bwp :
    wp S d J E e Φ ⊣⊢ gfp (fun W a => bwp S d (J W) a.1 a.2.1 a.2.2) (E, e, Φ) := by
  have h := gfp_gfp_diag (G := fun V W => wpStep (Expr := Expr) S d (Iface.const (J W)) V)
    (fun {V V' W W'} hV hW a => by
      obtain ⟨E, e, Φ⟩ := a
      exact fupd_mono (or_mono (wpPre_mono hV _) (J.mono hW _))) (E, e, Φ)
  have e1 : (fun X => wpStep (Expr := Expr) S d (Iface.const (J X)) X) = wpStep S d J := by
    funext X ⟨E, e, Φ⟩; rfl
  rw [e1] at h
  exact h.symm

end base

end NoStepIndex
