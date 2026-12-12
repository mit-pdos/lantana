module

public import NoStepIndex.ProgramLogic.Judgment.World
public import NoStepIndex.ProgramLogic.Judgment.CallSpec

/-! # Calls

The rule of a call of a call specification `C` (`CallSpec.gwp_call_le`): a call that satisfies
the specification, with the weakest preconditions it mentions at the guarded hypothesis usable
at once, is an operation of every interface that contains `C.iface`, at all hypotheses (for
`pwp`, `CallSpec.pwp_call_le`, `CallSpec.pwp_call`, and `CallSpec.pwp_call_sub` with the
containment found by instance search). Unions and the empty specification
(`CallSpec.gwp_iface_empty`, `CallSpec.gwp_iface_union`).

`C.Callable S d J T R` is the rule of a call from an interface or from a persistent handle
(`CallSpec.Callable.of_le`, `CallSpec.Callable.of_sub`, `CallSpec.Callable.of_closed`): the
operations of a library built on another are proved once, against the lower library's interface
or from its handle. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

/-! ## The rule of a call -/

namespace CallSpec

section call

variable {S : NSet Nm} {d : K → PROP} {C : CallSpec PROP Nm Expr Val} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- **The rule of a call**, against an interface `J` that contains the interface of the call
specification: a call that satisfies the call specification, with the weakest preconditions that
it mentions at the guarded hypothesis usable at once (the call is an operation, after which the
guarded hypothesis is usable), satisfies `gwp` against `J`, at all hypotheses. -/
theorem gwp_call_le {J : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : C.iface ≤ J) :
    C.spec (fun a => gwp S d J g g a.1 a.2.1 a.2.2) E e Φ ⊢ gwp S d J r g E e Φ :=
  (C.mono_post fun _ => gwp_value).trans <| iface_intro.trans <| (h _ _).trans iface_gwp

omit [BIAffine PROP] in
/-- The rule of a call against the interface of the call specification (`gwp_call_le`). -/
theorem gwp_call {r g : NSet Nm × Expr × (Val → PROP) → PROP} :
    C.spec (fun a => gwp S d C.iface g g a.1 a.2.1 a.2.2) E e Φ ⊢ gwp S d C.iface r g E e Φ :=
  gwp_call_le fun _ _ => .rfl

omit [BIAffine PROP] in
/-- The rule of a call for `pwp`, against an interface that contains the interface of the call
specification: the weakest preconditions that the specification mentions may be the coinduction
hypothesis or `pwp` (`gwp_call_le`). -/
theorem pwp_call_le {J : Iface PROP Nm Expr Val} {X : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : C.iface ≤ J) :
    C.spec (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) E e Φ ⊢ pwp S d J X E e Φ :=
  (C.mono (fun _ => or_elim gwp_base gwp_of_pwp) _ _ _).trans (gwp_call_le h)

omit [BIAffine PROP] in
/-- The rule of a call for `pwp` against the interface of the call specification
(`pwp_call_le`). -/
theorem pwp_call {X : NSet Nm × Expr × (Val → PROP) → PROP} :
    C.spec (fun a => iprop(X a ∨ pwp S d C.iface X a.1 a.2.1 a.2.2)) E e Φ ⊢
      pwp S d C.iface X E e Φ :=
  pwp_call_le fun _ _ => .rfl

end call

end CallSpec

/-! ## Calls against an ambient interface -/

namespace CallSpec

variable {S : NSet Nm} {d : K → PROP} {C C₁ C₂ : CallSpec PROP Nm Expr Val}
  {J : Iface PROP Nm Expr Val} {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
  {e : Expr} {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- The interface of the empty call specification and the empty interface give the same weakest
precondition, at all hypotheses. -/
theorem gwp_iface_empty {r g : NSet Nm × Expr × (Val → PROP) → PROP} :
    gwp S d (∅ : CallSpec PROP Nm Expr Val).iface r g E e Φ ⊣⊢ gwp S d ∅ r g E e Φ :=
  ⟨gwp_mono_iface iface_empty_le, gwp_of_empty⟩

omit [BIAffine PROP] in
/-- The interface of a union of call specifications and the union of their interfaces give the
same weakest precondition, at all hypotheses. -/
theorem gwp_iface_union {r g : NSet Nm × Expr × (Val → PROP) → PROP} :
    gwp S d (C₁ ∪ C₂).iface r g E e Φ ⊣⊢ gwp S d (C₁.iface ∪ C₂.iface) r g E e Φ :=
  ⟨gwp_mono_iface iface_union_le, gwp_mono_iface union_iface_le⟩

omit [BIAffine PROP] in
/-- `pwp_call_le` against an ambient interface that contains the interface of the call
specification, found by instance search. -/
theorem pwp_call_sub [Iface.Sub C.iface J] :
    C.spec (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) E e Φ ⊢ pwp S d J X E e Φ :=
  pwp_call_le Iface.Sub.le

omit [BIAffine PROP] in
/-- A call of one of two call specifications against the interface of their union and against
the union of their interfaces (`gwp_call_le`, with the containment found by instance search). -/
example {C₃ : CallSpec PROP Nm Expr Val} :
    (C₂.spec (fun a => pwp S d (C₁ ∪ (C₂ ∪ C₃)).iface ⊥ a.1 a.2.1 a.2.2) E e Φ ⊢
      pwp S d (C₁ ∪ (C₂ ∪ C₃)).iface ⊥ E e Φ) ∧
    (C₂.spec (fun a => pwp S d (C₁.iface ∪ C₂.iface) ⊥ a.1 a.2.1 a.2.2) E e Φ ⊢
      pwp S d (C₁.iface ∪ C₂.iface) ⊥ E e Φ) :=
  ⟨gwp_call_le Iface.Sub.le, gwp_call_le Iface.Sub.le⟩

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
  (`Callable.of_closed`, `Lock.callable` of `Examples/ProgramLogic/Library/Lock.lean`), or the library has its
  own rule of a call from `R`: a higher-order operation runs its callback at the guarded
  hypothesis (`WithLock.callable` of `Examples/ProgramLogic/Library/WithLock.lean`, from
  `WithLock.spec`).

A library whose operation proofs take `Callable` for the operations of another library is proved
once for both: against an interface that contains the lower library's, and linked with it later,
or from the lower library's handle, and then the two are one library with one link (the task
queue on the lock, `Examples/ProgramLogic/Library/TaskQueue.lean`). -/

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
  fun _ _ _ _ _ _ => sep_elim_right.trans (gwp_call_le h)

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

end NoStepIndex

end
