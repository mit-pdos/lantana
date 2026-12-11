import NoStepIndex.Program.Iface

/-! # Call specifications

A *call specification* (`CallSpec`) is the specification of the operations of a component in the
usual form of a specification of calls: a predicate on the call and its postcondition, which may
mention weakest preconditions (callbacks) through a family `W`. Its interface `C.iface` closes it
under evaluation contexts (`CallSpec.iface`, `CallSpec.iface_eq`, `CallSpec.iface_intro`); that
interface is composable (`CallSpec.composable_iface`) and has no operation at a value
(`CallSpec.notValue_iface`).

The algebra: the empty specification and unions, whose interfaces are the empty interface and
the unions of the interfaces (`CallSpec.iface_empty`, `CallSpec.iface_union`, and the
containments `CallSpec.iface_le_union_left`, …); *first-order* specifications, which take no
callback (`CallSpec.FirstOrder`); specifications that *frame persistent propositions*
(`CallSpec.PersFrame`, so their interfaces do, `CallSpec.persFrame_iface`); and families over
tokens (`CallSpec.family`, whose interface is the family of the interfaces,
`CallSpec.iface_family`). The rule of a call is in `NoStepIndex/Program/Call.lean`; linking a
call specification in `NoStepIndex/Program/Link.lean`. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

section

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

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
/-- The interface of a call specification has no operation at a value: a call is not a
value. -/
instance notValue_iface (C : CallSpec PROP Nm Expr Val) : C.iface.NotValue where
  not_value W E v Φ := by
    rw [iface_eq]
    iintro ⟨%ctx, %e, %h, H⟩
    obtain ⟨hctx, he⟩ := h
    icases C.not_value _ _ _ _ $$ H with %hnv
    have := hctx.toVal_eq_none_fill hnv
    rw [← he, toVal_coe] at this
    exact nomatch this

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The interface of a call specification is composable. -/
instance composable_iface (C : CallSpec PROP Nm Expr Val) : C.iface.Composable where
  toNotValue := notValue_iface C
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

end CallSpec

end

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

end NoStepIndex
