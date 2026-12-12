module

public import NoStepIndex.ProgramLogic.Judgment.Implements

/-! # The licence of a knowledge: families over tokens

A knowledge is a family `G : H → PROP` (`NoStepIndex/ProgramLogic/Knowledge/Claims.lean`). Here the
indices `h : H` are the *instances* of a library (a lock, a queue, an entry of a table of code)
and `G h` is the *token* of `h`: the knowledge licenses, for each instance `h` whose token `G h`
is held, the operations of that instance. For a family `J : H → Iface` of per-instance
interfaces, the licence is the interface "an operation of `J h`, for some `h` whose token `G h` is
given". It replaces an interface that mentions a run-time handle (the interface of the one queue
`q`) by a *static* one, over first-order instance data. In the declarations below the knowledge
is named `tok`. This file gives:

* the family as an interface (`Iface.family`, `Iface.family_intro`, `Iface.family_le`), which
  frames persistent propositions, is monotone in the mask, has no operation at a value, is
  composable or keeps the names of a library when every instance does (`Iface.persFrame_family`,
  `Iface.maskMono_family`, `Iface.notValue_family`, `Iface.composable_family`,
  `Iface.keepsNames_family`);
* the family as a call specification (`CallSpec.family`, `CallSpec.family_spec`,
  `CallSpec.family_intro`), first order or framing persistent propositions when every instance is
  or does (`CallSpec.firstOrder_family`, `CallSpec.persFrame_family`), whose interface is the
  family of the interfaces (`CallSpec.iface_family`, `CallSpec.iface_family_le`,
  `CallSpec.family_iface_le`); the shifts of the instances give a shift of the family
  (`CallSpec.Shift.family`);
* implementations of the instances, with persistent per-instance handles and a lookup that turns
  the handles of the family and a token into the handle of the instance under a masked update,
  implement the family (`CallSpec.Implements.family`): the knowledge is consistent, and linking
  (`CallSpec.pwp_link_implements`, `NoStepIndex/ProgramLogic/Judgment/Implements.lean`) closes it, together
  with the implementations of other libraries. Nothing depends on how the tokens are built: the
  tokens and the lookup are hypotheses (two checks without ghost state);
* from an instance to its family: given the persistent token `tok h`, a weakest precondition
  against the interface `J h` of the instance joined with an interface `J'` that contains the
  family is one against `J'` (`gwp_of_instance`; for call specifications
  `CallSpec.gwp_of_instance`, with the containment found by instance search). The token is
  carried along the coinduction and into every callback (`gwp_mono_iface_pers`,
  `NoStepIndex/ProgramLogic/Judgment/World.lean`), so the instance's interface and `J'` must frame
  persistent propositions. Client lemmas are stated against every interface that contains the
  per-instance interface (`[Iface.Sub (queueIface r q) J]`) and carry over to the static
  interface unchanged; the bridge iterates, one token per instance;
* handles: a client knows an instance by a call specification `C'` that presents it
  (`C'.iface ≤ (C h).iface`), and the handle `CallSpec.handle tok C C'` is the token of some
  instance that `C'` presents (`CallSpec.handle_intro`, `CallSpec.persistent_handle`). It removes
  the interface of `C'` from a weakest precondition (`CallSpec.gwp_of_handle`), and a call of `C'`
  given the handle is a call of the family (`CallSpec.pwp_call_handle`): the instance is never
  named.

A knowledge is obtained in two ways. At run time, by ghost tokens: a registry of instance data
hands out a persistent token when an instance is registered, and an invariant family holds the
handles of the registered instances, from which the lookup takes them (`NoStepIndex/Model/Tokens/`;
the static lock and task queue of `Examples/ProgramLogic/Static/`, the code table of
`Examples/ProgramLogic/Tokens/Closures.lean`). Statically, as what is known: claims about stored code are a
knowledge whose licence is the family, over that knowledge, of the specifications of single runs
(`Claims.runSpec`, `NoStepIndex/ProgramLogic/Knowledge/Claims.lean`); a consistent knowledge implements its
own licence with no handle (`Claims.Consistent.impl`).

Fitting in the tower is in `NoStepIndex/ProgramLogic/Level/Licence.lean`. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

/-! ## Families of interfaces over tokens -/

namespace Iface

variable {PROP : Type _} [BI PROP] {Nm Expr Val : Type _} {J' : Iface PROP Nm Expr Val}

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

/-! ## Families of composable interfaces -/

section ifaceFamily

variable {PROP : Type _} [BI PROP] {Nm Expr State Obs Val : Type _}
  [Language Expr State Obs Val] {H : Type _} {tok : H → PROP}

/-- The interface of a family of interfaces over tokens that are monotone in the mask is
monotone in the mask. -/
instance Iface.maskMono_family {J : H → Iface PROP Nm Expr Val} [hJ : ∀ h, (J h).MaskMono] :
    (Iface.family tok J).MaskMono :=
  ⟨fun W hW E E' e Φ hE =>
    exists_mono fun h => sep_mono_right ((hJ h).mask_mono W hW E E' e Φ hE)⟩

/-- The interface of a family of interfaces over tokens with no operation at a value has none:
an operation of the family is one of an instance. -/
instance Iface.notValue_family {J : H → Iface PROP Nm Expr Val} [hJ : ∀ h, (J h).NotValue] :
    (Iface.family tok J).NotValue where
  not_value W E v Φ := exists_elim fun h =>
    (sep_mono_right ((hJ h).not_value W E v Φ)).trans sep_false.1

/-- The interface of a family of composable interfaces over tokens is composable: the token is
carried along, and the instance is composable. -/
instance Iface.composable_family {J : H → Iface PROP Nm Expr Val} [hJ : ∀ h, (J h).Composable] :
    (Iface.family tok J).Composable where
  toMaskMono := Iface.maskMono_family
  ctx_frame ctx _ F W E e Ψ Φ := sep_exists_right.1.trans <| exists_mono fun h =>
    sep_assoc.1.trans (sep_mono_right ((hJ h).ctx_frame ctx F W E e Ψ Φ))

end ifaceFamily

/-! ## Families of call specifications over tokens -/

namespace CallSpec

section family

variable {PROP : Type _} [BI PROP] {Nm Expr State Obs Val : Type _}
  [Language Expr State Obs Val]

variable {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Q : Val → PROP}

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

end CallSpec

section

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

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
store of `Examples/ProgramLogic/Kernel/Store.lean`, whose switch is an instruction with an opaque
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
the containment (`CallSpec.handle_intro`, with `CallSpec.iface_le_of_spec` for a specification
whose calls are calls of the instance), and it removes the interface of `C'` from a weakest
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

/-! ## The implementation of a family -/

namespace CallSpec

variable {S : NSet Nm} {d : K → PROP} {C : CallSpec PROP Nm Expr Val}
  {J J' : Iface PROP Nm Expr Val} {T T₀ : NSet Nm} {R R₀ : PROP}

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

omit [BIAffine PROP] in
/-- The shifts of the instances of a family give a shift of the family, over the same tokens:
the token of the instance called passes through. -/
theorem Shift.family {H : Type _} {tok : H → PROP} {C C' : H → CallSpec PROP Nm Expr Val}
    (hs : ∀ h, (C h).Shift (C' h) S d J T R J') :
    (CallSpec.family tok C).Shift (CallSpec.family tok C') S d J T R J' :=
  fun E e Q hE => sep_exists_left.1.trans <| exists_mono fun h =>
    sep_left_comm.1.trans (sep_mono_right (hs h E e Q hE))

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

/-! ## Families that keep the names of a library -/

section keepsNames

variable {T : NSet Nm}

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- A family of interfaces that keep the names `T` keeps them. -/
instance Iface.keepsNames_family {H : Type _} {tok : H → PROP} {J : H → Iface PROP Nm Expr Val}
    [hJ : ∀ h, (J h).KeepsNames T] : (Iface.family tok J).KeepsNames T :=
  ⟨fun W E e Φ hE => exists_mono fun h => sep_mono_right ((hJ h).keeps W E e Φ hE)⟩

end keepsNames

end

end NoStepIndex

end
