import NoStepIndex.Core.Program.World
import NoStepIndex.Core.Program.CallSpec

/-! # Calls

The rule of a call of a call specification `C` (`CallSpec.gwp_call_le`): a call that satisfies
the specification, with the weakest preconditions it mentions at the guarded hypothesis usable
at once, is an operation of every interface that contains `C.iface`, at all hypotheses (for
`pwp`, `CallSpec.pwp_call_le`, `CallSpec.pwp_call`, and `CallSpec.pwp_call_sub` with the
containment found by instance search). Unions and the empty specification
(`CallSpec.gwp_iface_empty`, `CallSpec.gwp_iface_union`).

* `C.Callable S d J T R`, the rule of a call from an interface or from a persistent handle
  (`CallSpec.Callable.of_le`, `CallSpec.Callable.of_sub`, `CallSpec.Callable.of_closed`): the
  operations of a library built on another are proved once, against the lower library's
  interface or from its handle.
* From an instance to its family over tokens: given the persistent token, a weakest precondition
  against the instance's interface is one against an interface that contains the family
  (`gwp_of_instance`, `CallSpec.gwp_of_instance`).
* Handles: an instance of a family presented by a call specification (`CallSpec.handle`,
  `CallSpec.gwp_of_handle`, `CallSpec.pwp_call_handle`). -/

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
  (`Callable.of_closed`, `Lock.callable` of `Examples/Library/Lock.lean`), or the library has its
  own rule of a call from `R`: a higher-order operation runs its callback at the guarded
  hypothesis (`WithLock.callable` of `Examples/Library/WithLock.lean`, from
  `WithLock.spec`).

A library whose operation proofs take `Callable` for the operations of another library is proved
once for both: against an interface that contains the lower library's, and linked with it later,
or from the lower library's handle, and then the two are one library with one link (the task
queue on the lock, `Examples/Library/TaskQueue.lean`). -/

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

/-! ## Instances of families over tokens

A client lemma stated against every interface that contains the interface `J h` of one instance
(the interface of the one queue `q`) applies to a static interface `J'` that contains the family
`Iface.family tok J`, given the persistent token `tok h`: under the token, the instance's
interface is contained in the family (`gwp_of_instance`, and `CallSpec.gwp_of_instance` for
call specifications, with the containment found by instance search). The token is carried along
the coinduction by `gwp_mono_iface_pers`, which needs `J h` and `J'` to frame persistent
propositions (`Iface.PersFrame`). The bridge iterates, one token per instance.

A family of call specifications is linked through its implementation
(`CallSpec.Implements.family`). An interface that is not a call specification (the context
store of `Examples/Kernel/Store.lean`, whose switch is an instruction with an opaque
continuation) is linked by `pwp_link` itself (there `pwp_link_mask_union`). -/

section familyInstance

variable {S : NSet Nm} {d : K → PROP} {J' : Iface PROP Nm Expr Val}
  {X r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}
  {H : Type _} {tok : H → PROP} {h : H}

/-- **The bridge from an instance to its family.** Given the persistent token of the instance
`h`, a weakest precondition against the interface `J h` of the instance joined with an interface
`J'` that contains the interface of the family is one against `J'`, at the same hypotheses: an
operation of `J h` is one of the family with the token (`Iface.family_intro`), and the token
enters the continuations of every step and every operation (`gwp_mono_iface_pers`). -/
theorem gwp_of_instance [Persistent (tok h)] {J : H → Iface PROP Nm Expr Val}
    [(J h).PersFrame] [J'.PersFrame] (hJ : Iface.family tok J ≤ J') :
    tok h ∗ gwp S d (J h ∪ J') r g E e Φ ⊢ gwp S d J' r g E e Φ := by
  refine gwp_mono_iface_pers fun W a =>
    sep_or_left.1.trans (or_elim ?_ (Iface.PersFrame.pers_frame _ W a))
  exact (sep_mono_left persistent_sep_dup_mp).trans <| sep_assoc.1.trans <|
    (sep_mono_right (Iface.PersFrame.pers_frame _ W a)).trans <|
      Iface.family_intro.trans (hJ _ _)

/-- **The bridge for a family of call specifications.** Given the persistent token of the instance
`h`, a weakest precondition against the interface of the call specification `C h` joined with an
interface `J'` that contains the interface of the family `CallSpec.family tok C` (found by
instance search) is one against `J'`, at the same hypotheses. So a client lemma proved against
every interface that contains `(C h).iface` holds, unchanged, against the static interface. -/
theorem CallSpec.gwp_of_instance [Persistent (tok h)] {C : H → CallSpec PROP Nm Expr Val}
    [(C h).PersFrame] [J'.PersFrame] [Iface.Sub (CallSpec.family tok C).iface J'] :
    tok h ∗ gwp S d ((C h).iface ∪ J') r g E e Φ ⊢ gwp S d J' r g E e Φ :=
  NoStepIndex.gwp_of_instance (J := fun h => (C h).iface)
    (Iface.le_trans CallSpec.family_iface_le Iface.Sub.le)

/-- The bridge iterates: with the tokens of two instances `h₁` and `h₂`, a weakest precondition
against `(C h₁).iface ∪ ((C h₂).iface ∪ J')` is one against `J'`. The first step finds the
containment of the family in `(C h₂).iface ∪ J'` and its framing by instance search. -/
example [∀ h, Persistent (tok h)] {C : H → CallSpec PROP Nm Expr Val} [∀ h, (C h).PersFrame]
    [J'.PersFrame] [Iface.Sub (CallSpec.family tok C).iface J'] {h₁ h₂ : H} :
    tok h₁ ∗ tok h₂ ∗ pwp S d ((C h₁).iface ∪ ((C h₂).iface ∪ J')) X E e Φ ⊢
      pwp S d J' X E e Φ :=
  sep_left_comm.1.trans <| (sep_mono_right CallSpec.gwp_of_instance).trans
    CallSpec.gwp_of_instance

end familyInstance

/-! ## Handles: an instance of a family, presented by a specification

The bridge `CallSpec.gwp_of_instance` names the instance `h`, and the client's per-instance
interface must be `(C h).iface` itself. A client knows an instance by what it says: the lock `l`
protecting the proposition `P` (`lockIface l P`), where the instance of the static library is the
pair of `l` and an entry `x` of a table whose entry `Res x` is `P` only up to equivalence. An
instance `h` is *presented* by a call specification `C'` when `C'.iface ≤ (C h).iface`; the
*handle* `CallSpec.handle tok C C'` is the token of some instance that `C'` presents. It is
persistent when the tokens are (`CallSpec.persistent_handle`), it is introduced from a token and
the containment (`CallSpec.handle_intro`), and it removes the interface of `C'` from a weakest
precondition against an ambient interface that contains the family (`CallSpec.gwp_of_handle`:
monotonicity in the interface, then `CallSpec.gwp_of_instance`). A call of `C'` given the handle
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
against `J'`, at the same hypotheses: the interface of `C'` grows into that of the instance
(`gwp_mono_iface`), and the token removes it (`CallSpec.gwp_of_instance`). -/
theorem CallSpec.gwp_of_handle {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    [∀ h, Persistent (tok h)] [∀ h, (C h).PersFrame] [J'.PersFrame]
    [Iface.Sub (CallSpec.family tok C).iface J'] :
    CallSpec.handle tok C C' ∗ gwp S d (C'.iface ∪ J') r g E e Φ ⊢ gwp S d J' r g E e Φ := by
  rw [CallSpec.handle_eq]
  iintro ⟨⟨%h, #Htok, %hle⟩, Hwp⟩
  iapply CallSpec.gwp_of_instance (tok := tok) (C := C) (h := h)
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

end NoStepIndex
